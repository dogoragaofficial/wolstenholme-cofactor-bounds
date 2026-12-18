#!/usr/bin/env python3
"""Screen all local Lean sources for shortcuts, including unimported files.

This is a lexical guard for the proof files in this repository. It does not
parse arbitrary Lean or replace checking the compiled theorem dependencies.
Run with Python 3.10+ from any directory. No Lean installation is needed.
"""
import argparse
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|postulate|constant|opaque|native_decide|"
    r"ofReduceBool|ofReduceNat|implemented_by|extern|unsafe|partial|"
    r"run_cmd|run_tac|run_elab|elab|elab_rules|macro|macro_rules|initialize|"
    r"builtin_initialize|skipKernelTC)\b|#(?:eval|run)\b"
)


def code(source: str) -> str:
    """Mask line comments, nested Lean block comments and ordinary strings.

    Leave newlines intact for diagnostics. Reject special quoting forms that
    this small scanner cannot handle reliably, rather than overlooking code.
    """
    out = list(source)
    depth = i = 0
    while i < len(source):
        start = i
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith("--", i):
            i = source.find("\n", i)
            if i < 0:
                i = len(source)
        elif source[i] == '"':
            if i and source[i-1] in "!#r'":
                raise ValueError("unsupported string or character literal")
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            if i >= len(source):
                raise ValueError("unterminated string")
            i += 1
        elif source[i] in "«»":
            raise ValueError("unsupported quoted identifier")
        else:
            i += 1
            continue
        for j in range(start, i):
            if source[j] != "\n":
                out[j] = " "
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


def scan(root: Path = ROOT) -> dict[str, str]:
    """Return original sources keyed by module name, after a fail-closed scan."""
    sources = {}
    seen = set()

    def fail(error):
        raise error

    for folder, dirs, files in os.walk(root, onerror=fail):
        base = Path(folder)
        if base == root:
            dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
        for name in dirs:
            if (base / name).is_symlink():
                raise ValueError(f"linked directory: {base / name}")
        for name in sorted(files):
            if not name.lower().endswith(".lean"):
                continue
            path = base / name
            rel = path.relative_to(root)
            parts = rel.with_suffix("").parts
            module = ".".join(parts)
            if (path.is_symlink() or not path.is_file() or rel.suffix != ".lean"
                    or not all(NAME.fullmatch(p) for p in parts) or module.casefold() in seen):
                raise ValueError(f"unsupported or ambiguous Lean path: {rel}")
            seen.add(module.casefold())
            source = path.read_bytes().decode("utf-8")
            try:
                masked = code(source)
            except ValueError as exc:
                raise ValueError(f"{rel}: {exc}") from exc
            match = BANNED.search(masked)
            if match:
                line = masked.count("\n", 0, match.start()) + 1
                raise ValueError(f"{rel}:{line}: forbidden token {match[0]!r}")
            sources[module] = source
    if not sources:
        raise ValueError("no local Lean sources")
    return sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    files = scan()
    print(f"PASS  Scanned {len(files)} local Lean sources. No banned tokens found.")
    print("Source scan only. Use lean_replay.py to check theorem dependencies.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL  {exc}")
