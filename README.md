# Cofactors and sparse digits in the converse of Wolstenholme’s theorem

**Mathias Lin research project · 18 December 2026 · AI-assisted draft for independent review**

[Read the paper](paper/Cofactors.pdf) · [Research log](RESEARCH_LOG.md) · [Literature review](docs/previous-work.md) · [Lean declarations](Audit.lean) · [Recorded dependencies](evidence/axioms.txt)

Let $w(n)=\binom{2n-1}{n-1}$, and write $C_r(n)$ for $w(n)\equiv1\pmod{n^r}$. For a prime divisor $p$ of $n$, put $m=n/p^{v_p(n)}$. This is the cofactor after removing **every** factor of $p$.

> **Unconditional cofactor theorem.** If $2\le m\le226$, then $C_1(n)$ holds exactly for $n=27173$, and $C_2(n)$ and $C_3(n)$ both fail. The same conclusion holds through 250 except for the seven unclassified cofactors 227, 231, 235, 237, 243, 245 and 249.

There is no bound on $p$, its exponent or the size of $n$. The [original theorem](https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers) by Tyler B. Hughes ends at 140. This study covers 86 further consecutive cofactors and 17 more beyond them. The seven gaps indicate missing certificates, with no known counterexample in those rows. The small-prime branch $p<m$ is proved for **all** the added rows through 250.

## What changes mathematically

- **Genuine infinite families.** For $p\ge5$, a reduced base-$p$ cofactor using only zeros and ones cannot pass at weight 3 for $kr\ge1$, or at weights 5 or 15 for $kr\ge3$, where $n=mp^k$. There is no bound on the spacing. Other exclusions concern three ternary ones and cofactors just below half a prime power.
- **Sharp local thresholds.** For every odd prime, fix $k\ge0$ and exactly $s$ ones, the lowest at position zero of $m$. Modulo $p^3$, all lifts of $2^{s-1}\pmod p$ occur as $w(mp^k)$ exactly when $s\ge(3p-1)/2$. Every lift has infinitely many distinct representatives exactly when $s\ge(3p+1)/2$. See the [ternary correction and final theorems](Extension/TernarySpectrum.lean).
- **Higher precision.** Put $t=s-1$. At precision $p^E$ with $E\ge3$, it suffices to have $t\ge 3(p-1)/2+(E-3)(p-1)$. Strict inequality gives unboundedly many representatives. Sharpness above the cube remains open. Even passing every required digit at one prime cannot establish a global solution.
- **Published block formula.** [Shift.lean](Extension/Shift.lean) proves the corrected separated-block identity and checks two counterexamples to a displayed step of Berend and Harmse. Their unrestricted occurrence conclusion survives. See §10.2 of the paper and the [prior-work analysis](docs/previous-work.md).

These are results of this investigation with explicit antecedents. No priority claim or resolution of the full converse is made. Neither publication nor peer review is implied.

## Verification status

Two [fresh serial builds](evidence/build.txt) compiled **54 distinct Lean modules**. The main build checked 52 modules and the separate shift counterexample checked five, including three in common. All [93 main declarations](evidence/axioms.txt) and [two additional declarations](evidence/collision-axioms.txt) passed. Their only dependencies on axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. The main report matched the development audit exactly. [The build driver](tools/lean_replay.py) checks the source digest and ordered dependency reports. The source checks reject unfinished proofs, custom axioms and native evaluation.

**Numerical replication.** The independent mixed-integer search completed all 3,192 work units through $2\cdot10^{13}$ and recovered all nine mixed candidates. The [combined census](evidence/census.txt) agrees with Hughes at both cutoffs. The [full transcript](evidence/mixed-transcript.json.gz) includes every work unit. The search and the [57 higher-precision experiments](docs/higher.md) are computational evidence. The [shift counterexample](Collision.lean) is also proved in Lean.

The numerical search is separate from the cofactor theorem. The [prime scan](docs/prime-scan.md) checked every prime from 5 through 4,472,135. Its only fourth-power hits are 16,843 and 2,124,679. This independently covers the bases needed through $2\cdot10^{13}$. It does not duplicate the published prime search all the way to $10^{11}$. The [baseline replay](docs/baseline.md) takes Hughes's nine mixed candidates as input. A [separate C++ program](docs/numerics.md) obtains candidates directly from the integer bound. The flag in the baseline JSON describes only that first script. The standalone search and its transcript are checked separately.

## Start here

Use Python 3.11 or later. These checks require no network, external libraries, pre-generated objects or sign-in. Extract the archive into a new directory and run from its root.

```sh
python -B tools/verify.py
```

This checks the file manifest, all project Lean sources, factor tables, generated files, exact arithmetic, negative tests, supporting experiments, the saved dependency report and included search transcripts. It does not run Lean or repeat the long C++ sweeps. The manifest detects file changes relative to this edition. It does not authenticate the publisher.

A second accounting of the 47 small-prime candidates appears in [the literature appendix](docs/previous-work.md). Run `python -B tools/overlap.py` to regenerate [the witnesses](evidence/overlap.txt). The separate count checks how often a change of prime puts the integer within Hughes’s original theorem.

### Fresh Lean build

Install Git and Lean via elan. The project pins Lean 4.35.0 and nine package revisions, including mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Allow sufficient free disk for the mathlib cache. Use a short extraction path on Windows. Fetch the pinned dependencies and run the complete verification.

```sh
lake exe cache get
python -B tools/verify.py --lean
```

Alternatively use `python -B tools/lean_replay.py --mathlib-roots` to list the required mathlib imports for a selective cache download. A prepared installation can set `WOLSTENHOLME_LEAN` and `WOLSTENHOLME_PACKAGES` together to absolute paths for the Lean executable and the matching Lake packages directory. The checked build trusts the installed Lean kernel, standard libraries and package caches. It checks dependency Git revisions and uses a fresh temporary object directory, avoiding all prior local build outputs. Run `python -B tools/lean_replay.py --plan` for the module order and source digest.

For a separate transcript, run `python -B tools/lean_replay.py --save new-audit.txt` with an unused filename. Add `--collision` to build the shift example separately, again choosing an unused filename. The `--check-report` option only reads existing output. See [provenance](PROVENANCE.md) for cloning and comparing the source. Add `--upstream ../hughes` to the verification command to include that comparison.

### Full numerical replay

The two long programs use exact C++17 integer arithmetic on 64-bit targets. The prime scan compares every residue with the supplied compressed table. The mixed program is checkpointed. Adjust the job count for available memory and cores. Use one writer per output directory. Detailed compilation and testing instructions are in [prime-scan.md](docs/prime-scan.md) and [numerics.md](docs/numerics.md).

```sh
c++ -O3 -std=c++17 tools/prime_scan.cpp -o prime_scan
python -B tools/prime_check.py --replay ./prime_scan
c++ -O3 -std=c++17 tools/mixed.cpp -o mixed
python -B tools/mixed_sweep.py --exe ./mixed --jobs 4 --limit 20000000000000 --output run
python -B tools/mixed_sweep.py --audit-only --limit 20000000000000 --output run
python -B tools/compare_mixed.py run/summary.json
```

### Proof and data guide

All extension names begin with `WolstenholmeConversePrimePowers.Extension`. The top-level [import](Extension.lean) exposes the following results. The extra shift example has a separate [entry point](Collision.lean).

| Question | Lean source and entry points |
|---|---|
| Original and extended ranges | [Hughes](Extension/Hughes.lean), [cofactor_le_200 and cofactor_le_210](Extension/Results.lean), [cofactor_le_226 and cofactor_checked](Extension/Beyond.lean) |
| The first new case, including $p=3,47$ | [cofactor141_all](Extension/Small141.lean), [derivation](docs/small.md) |
| Arithmetic and primality | [Small](Extension/Small.lean), [Large](Extension/Large.lean), [Core](Extension/Core.lean), [Extra](Extension/Extra.lean) |
| Pair formula and exclusions | [Ones](Extension/Ones.lean), [Obstruction](Extension/Obstruction.lean), [TernaryFormula](Extension/TernaryFormula.lean) |
| Exact thresholds | [PairBounds](Extension/PairBounds.lean), [Spectrum](Extension/Spectrum.lean), [TernarySpectrum](Extension/TernarySpectrum.lean), [counting details](docs/spectrum.md) |
| Lifting, blocks and prime-local limitations | [WeightFinal](Extension/WeightFinal.lean), [Improved](Extension/Improved.lean), [Local](Extension/Local.lean), [Structural](Extension/Structural.lean), [supporting analysis](docs/structural.md) |
| Counterexamples to stronger claims | [Controls](Extension/Controls.lean), [SmallAudit](Extension/SmallAudit.lean), [Shift](Extension/Shift.lean) |

To reconstruct every table from the saved hints, see [discovery](discovery/README.md). The [large](data/large.csv) and [small](data/small.csv) witness files use ordinary decimal integers. Avoid spreadsheet software that rounds them. The trials in §5 of the structural notes and the empirical census are computational evidence outside Lean.

### Manuscript

The PDF is self-contained for reading. For a new typeset copy use a scratch copy of the project and run `python -m pip install typst==0.15.2`, then `python paper/build.py`. The build reads the exact tables and computes the displayed coverage. PDF metadata and fonts may vary between environments. File notices and source selection are described in [NOTICE](NOTICE) and [PROVENANCE.md](PROVENANCE.md).
