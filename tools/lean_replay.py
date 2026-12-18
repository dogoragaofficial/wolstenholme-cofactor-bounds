#!/usr/bin/env python3
"""Rebuild Extension and Audit in dependency order, then check every audit result.

Run after installing the pinned Lake packages and fetching the mathlib cache.
By default this uses Lake's Lean binary and the project's .lake/packages.
For an existing installation set both WOLSTENHOLME_LEAN (absolute executable)
and WOLSTENHOLME_PACKAGES (absolute path to the matching .lake/packages).
Nothing is written to the project object cache. See --help for shorter checks.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from check_sources import ROOT, code, scan

ROOTS = ("Extension", "Audit")
TOOLCHAIN = "leanprover/lean4:v4.35.0"
LEAN_REV = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"(?:(?:public|meta|private)\s+)*import\s+([\w.]+)")
PRINT = re.compile(r"#print\s+axioms\s+([\w']+(?:\.[\w']+)+)")
REPORT = re.compile(
    r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\[\]]+)\])"
)


def plan(sources, roots=ROOTS):
    """This project's headers use one import per line. Reject unknown local roots."""
    order, active, finished, mathlib = [], set(), set(), set()

    def visit(name):
        if name in finished:
            return
        if name in active:
            raise ValueError(f"cyclic import at {name}")
        if name not in sources:
            raise ValueError(f"missing local module {name}")
        active.add(name)
        for line in code(sources[name]).splitlines():
            if not re.search(r"\bimport\b", line):
                continue
            match = IMPORT.fullmatch(line.strip())
            if not match:
                raise ValueError(f"unsupported import in {name}: {line}")
            dep = match[1]
            if dep == "Mathlib" or dep.startswith("Mathlib."):
                mathlib.add(dep)
            elif dep.split(".")[0] not in {"Lean", "Init", "Std"}:
                visit(dep)
        active.remove(name)
        finished.add(name)
        order.append(name)

    for root in roots:
        visit(root)
    if order[-1] != roots[-1]:
        raise ValueError("the proof must not depend on the audit")
    return order, sorted(mathlib)


def audit_names(source):
    names = []
    for line in code(source).splitlines():
        line = line.strip()
        if not line or line == "module" or IMPORT.fullmatch(line):
            continue
        match = PRINT.fullmatch(line)
        if not match:
            raise ValueError(f"unsupported Audit.lean command: {line}")
        names.append(match[1])
    if not names or len(set(names)) != len(names):
        raise ValueError("Audit.lean requires a nonempty list of unique qualified names")
    return names


def check_report(text, expected):
    """Parse only the dedicated Audit output, never a concatenated build log."""
    seen = []
    pos = 0
    for match in REPORT.finditer(text):
        if text[pos:match.start()].strip():
            raise ValueError(f"unexpected audit output near {text[pos:pos+120]!r}")
        name, raw = match.groups()
        axioms = [] if raw is None else [x.strip() for x in raw.split(",")]
        if len(axioms) != len(set(axioms)) or not set(axioms) <= STANDARD:
            raise ValueError(f"{name}: duplicate or nonstandard axioms: {axioms}")
        seen.append(name)
        pos = match.end()
    if text[pos:].strip():
        raise ValueError(f"unexpected audit output near {text[pos:pos+120]!r}")
    if seen != expected:
        raise ValueError(f"expected {len(expected)} reports in Audit.lean order, got {len(seen)}"
                         f", missing {sorted(set(expected)-set(seen))}"
                         f", extra {sorted(set(seen)-set(expected))}")


def output(cmd, cwd=ROOT, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, encoding="utf-8")
    if proc.stderr:
        print(proc.stderr, end="", file=sys.stderr)
    if proc.returncode:
        raise ValueError(f"{cmd[0]} returned {proc.returncode}\n{proc.stdout}")
    return proc.stdout


def installation():
    if (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise ValueError("lean-toolchain differs from the release pin")
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    revisions = {pkg["name"]: pkg["rev"] for pkg in manifest["packages"]}
    if revisions.get("mathlib") != MATHLIB_REV or len(revisions) != len(manifest["packages"]):
        raise ValueError("unexpected mathlib revision or duplicate package")
    binary = os.environ.get("WOLSTENHOLME_LEAN")
    directory = os.environ.get("WOLSTENHOLME_PACKAGES")
    if bool(binary) != bool(directory):
        raise ValueError("set both WOLSTENHOLME_LEAN and WOLSTENHOLME_PACKAGES or neither")
    if binary:
        lean, packages = Path(binary), Path(directory)
    else:
        # Ask Lake once. Invoking Lake per file could reload stale project
        # objects from .lake/build even if our own output directory is clean.
        prefix = output(["lake", "env", "lean", "--print-prefix"]).strip()
        lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        packages = ROOT / ".lake/packages"
    if not lean.is_absolute() or not packages.is_absolute():
        raise ValueError("the Lean executable and package directory must use absolute paths")
    version = output([lean, "--version"]).strip()
    if not version.startswith("Lean (version 4.35.0, ") or f"commit {LEAN_REV}," not in version:
        raise ValueError(f"unexpected Lean build: {version}")
    print(version)
    paths = []
    for name, rev in revisions.items():
        if not re.fullmatch(r"[\w-]+", name):
            raise ValueError(f"invalid package name: {name}")
        folder = packages / name
        if output(["git", "rev-parse", "HEAD"], cwd=folder).strip() != rev:
            raise ValueError(f"{name} checkout differs from lake-manifest.json")
        lib = folder / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
    print(f"Checked {len(revisions)} package revisions, including mathlib {MATHLIB_REV}.")
    return lean, paths


def replay(sources, order, mathlib, existing):
    lean, paths = installation()
    for dep in mathlib:
        obj = Path(*dep.split(".")).with_suffix(".olean")
        if not any((p / obj).is_file() for p in paths):
            raise ValueError(f"fetch the pinned mathlib cache for {dep} first")
    for name in order:
        obj = Path(*name.split(".")).with_suffix(".olean")
        if any((p / obj).exists() for p in paths):
            raise ValueError(f"dependency cache shadows local module {name}")
    with tempfile.TemporaryDirectory(prefix="wolstenholme-") as tmp:
        work = Path(tmp)
        objects = work / "obj"
        if existing is not None:
            if not existing.is_absolute() or not existing.is_dir():
                raise ValueError("--audit-only requires an existing absolute object directory")
            for name in order[:-1]:
                obj = existing.joinpath(*name.split(".")).with_suffix(".olean")
                if not obj.is_file():
                    raise ValueError(f"missing cached dependency: {obj}")
            print("AUDIT ONLY  Using existing objects. Source correspondence is not verified.")
            paths.append(existing)
            targets = [order[-1]]
        else:
            print(f"FRESH BUILD  {len(order)} local modules, including Audit.")
            targets = order
        # The installed packages precede the local objects so an unrelated
        # partial Mathlib tree in a supplied cache cannot mask dependencies.
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths + [objects])))
        env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
        for name in targets:
            src = Path(*name.split(".")).with_suffix(".lean")
            dest = objects / src.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            (work / src).parent.mkdir(parents=True, exist_ok=True)
            (work / src).write_bytes(sources[name].encode("utf-8"))
            start = time.monotonic()
            print(f"Checking {name}", flush=True)
            result = output([lean, "-j1", "-s", "256000", "-DautoImplicit=false",
                             "-DrelaxedAutoImplicit=false", "-o", dest, src], cwd=work, env=env)
            if not dest.is_file() or "uses `sorry`" in result or "sorryAx" in result:
                raise ValueError(f"incomplete proof in {name}")
            if name != order[-1] and result:
                print(result, end="")
            print(f"OK  {name} ({time.monotonic()-start:.1f} s)", flush=True)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--collision", action="store_true",
                        help="independently build the fifth-digit counterexample and its audit")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit-only", type=Path, metavar="ABS_OBJ_DIR",
                      help="check only Audit.lean against an existing local object directory")
    mode.add_argument("--check-report", type=Path, metavar="FILE",
                      help="inspect saved audit output without invoking Lean")
    mode.add_argument("--plan", action="store_true", help="list local modules in build order")
    mode.add_argument("--mathlib-roots", action="store_true", help="list required mathlib imports")
    parser.add_argument("--save", type=Path, metavar="NEW_FILE",
                        help="save the validated output of Audit.lean to a new file")
    args = parser.parse_args()
    if args.save and (args.plan or args.mathlib_roots or args.check_report or args.save.exists()
                      or args.save.suffix.lower() in {".lean", ".olean"}):
        parser.error("--save needs a new, non-source path and a Lean invocation")
    sources = scan()
    roots = ("Collision","CollisionAudit") if args.collision else ROOTS
    order, mathlib = plan(sources, roots)
    expected = audit_names(sources[roots[-1]])
    if args.mathlib_roots:
        print(*mathlib, sep="\n")
        return
    digest = hashlib.sha256()
    for name in order:
        digest.update(name.encode("ascii") + b"\0" + hashlib.sha256(sources[name].encode()).digest())
    print(f"Local source SHA-256 {digest.hexdigest()}")
    if args.plan:
        print(*order, sep="\n")
        print(f"{len(order)} local modules, {len(expected)} audit entries.")
        return
    if args.check_report:
        print("SAVED REPORT ONLY  No Lean process was run.")
        text = args.check_report.read_text(encoding="utf-8-sig")
    else:
        text = replay(sources, order, mathlib, args.audit_only)
    check_report(text, expected)
    if scan() != sources:
        raise ValueError("local sources changed during verification")
    if args.save:
        with args.save.open("x", encoding="utf-8", newline="\n") as f:
            f.write(text)
    print(text, end="" if text.endswith("\n") else "\n")
    print(f"PASS  All {len(expected)} requested declarations use only standard axioms.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    try:
        main()
    except (OSError, ValueError, KeyError) as exc:
        sys.exit(f"FAIL  {exc}")
