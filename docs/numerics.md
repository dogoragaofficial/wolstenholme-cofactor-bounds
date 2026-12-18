# Reproducing the bounded Wolstenholme search

This note describes an independent numerical check of [Hughes, sixth edition, §5, Lemma 44 and Proposition 45](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-paper.pdf#page=6). See the [README](../README.md) for the status of the long search and the evidence available with this revision. The Lean cofactor classification is independent of every computation described here.

## What is being counted?

For a composite integer $n>1$, put

$$
w(n)=\binom{2n-1}{n-1},\qquad B(n)=\binom{2n}{n}=2w(n),
\qquad C_r(n)\iff w(n)\equiv1\pmod{n^r}.
$$

Hughes excludes even composites from $C_1$. For odd $n$, the **radical test** checks $B(n)\equiv2\pmod p$ for each distinct prime $p\mid n$. This is equivalent to $w(n)\equiv1\pmod{\operatorname{rad}(n)}$, where the radical is the product of those primes. Every $C_1$ solution passes. The converse can fail when a prime divides $n$ more than once. For example, $333=3^2\cdot37$ passes, but $w(333)\equiv7\pmod9$.

We call an odd composite **mixed** if it has at least two distinct prime factors. Its complement among odd composites consists of the prime powers $p^e$, $e\ge2$. The upper endpoint $N$ is always included.

| Evidence | What it establishes | What it takes as input |
|---|---|---|
| [Python reconstruction](../tools/survivors.py) | Enumerates prime powers at both limits and exhausts all odd composites through $10^7$ | At the larger limits, the nine mixed rows printed by Hughes |
| [Local residue checks](../tools/baseline.py) | Classifies each listed mixed row and tests the two exceptional prime bases | The individual candidate values |
| [C++ search](../tools/mixed.cpp) | Generates mixed radical survivors from $N$ and the specified least-prime ranges | No list of expected hits or results from the original sweep |
| [Transcript audit](../tools/mixed_archive.py) | Checks the work schedule, recorded counts and consistency of the returned hits | The run manifest, raw outputs and summary |

### Comparison targets

The following counts reconstruct Hughes's Table 2 **using his mixed list**. They are targets for the independent search. The reconstruction script uses an external theorem on Wolstenholme primes for its last two columns. The [independent prime-base computation](prime-scan.md) tests the complete range needed here.

| $N$ | Odd composite prime powers | Radical survivors | $C_1$ prime powers | $C_1$ mixed | Total $C_1$ | $C_2$ | $C_3$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^{12}$ | 80,032 | 80,041 | 79,724 | 3 | 79,727 | 1 | 0 |
| $2\cdot10^{13}$ | 317,613 | 317,622 | 317,086 | 3 | 317,089 | 2 | 0 |

All nine printed rows pass the radical test. The table gives a local witness to the first failed condition for each one. The modulus $M$ divides $n$ when $C_1$ fails, and divides $n^2$ for the three $C_1$ solutions that fail $C_2$.

| $n$ | First failure | $M$ | $w(n)\bmod M$ |
|---:|:---:|---:|---:|
| 333 | $C_1$ | 9 | 7 |
| 27,173 | $C_2$ | 841 | 117 |
| 30,899 | $C_1$ | 2,809 | 1,591 |
| 61,479 | $C_1$ | 243 | 175 |
| 115,625 | $C_1$ | 3,125 | 2,166 |
| 708,831 | $C_1$ | 243 | 34 |
| 2,001,341 | $C_2$ | 619,369 | 502,894 |
| 2,126,493 | $C_1$ | 729 | 520 |
| 16,024,189,487 | $C_2$ | 4,794,039,121 | 3,865,890,327 |

The function `mixed_cases()` factors each row. It evaluates $w(n)$ modulo every exact prime power dividing $n$ by tracking the exponent of the prime in the factorials and dividing their remaining unit parts. For each of the three passing rows it computes a further residue modulo the square of the smaller prime. The results appear in [`baseline.json`](../evidence/baseline.json). A match in the **number** of rows alone is insufficient. Compare the actual sorted lists at each limit.

## Why the mixed search covers the range

Write $q$ for the least prime factor of $n$, put $n=qm$ and set $M=\lfloor N/q\rfloor$. Here $m$ can still contain factors of $q$. Every prime factor of $m$ is at least $q$. For $h=(q-1)/2$ define $c_d=\binom{2d}{d}$ and let $D_q(m)$ be the product of $c_d$ over the base-$q$ digits of $m$, including multiplicities.

Multiplication by $q$ appends a zero, with $c_0=1$. Kummer's theorem rules out a carry in doubling $m$, since it would force $q\mid B(n)$. Lucas's theorem then gives precisely the two conditions at $q$,

$$
0\le d\le h\quad\text{for every digit},\qquad D_q(m)\equiv2\pmod q.
$$

All allowed $c_d$ are units modulo $q$. The implementation splits at $q^3=N$, as in Hughes's least-prime approach. It uses its own digit matching, factorization and local tests.

### When $q^3\le N$

Split $m=u q^j+v$, $0\le v<q^j$. Among $j\ge1$ with $q^j\le M$, choose the one minimizing the sum of the numbers of allowed lower halves and upper halves. This choice affects only running time.

1. Enumerate the allowed $v$ and group them by $D_q(v)\bmod q$ and parity.
2. Enumerate allowed $u$ from zero through $\lfloor M/q^j\rfloor$. Look up exactly those $v$ of opposite parity with product $2D_q(u)^{-1}\bmod q$. Keep $q\le m\le M$.
3. Strip every remaining factor $q$ from $m$ and discard pure prime powers. Factor the remainder by trial division, with a sieve for early recognition of primes. Reject if a divisor smaller than $q$ occurs. For every other distinct factor $r$, apply the digit test in base $r$ to the **original** $n$.

The decomposition is unique, including leading zeros and $u=0$. Since $q^j$ is odd, opposite parities give exactly the odd $m$. Trial primes through $\lfloor\sqrt N\rfloor$ suffice. When a single $q$ is split across workers, each work unit takes a separate residue class of the zero-based **position** of $u$ in its ordered enumeration. Each unit constructs the same lower table. Every upper position belongs to exactly one unit.

### When $q^3>N$

Now $m<q^2$. A composite $m$ would have a factor smaller than $q$, so $m$ must be prime. The case $m=q$ is a prime power. For $q<m\le2q$, doubling $q$ carries in base $m$, so the test at $m$ fails. Hence $m>2q$. This proves the global stopping point $q\le\lfloor\sqrt{N/2}\rfloor$, since the other branch has $2q^2\le q^3\le N$.

Write $m=aq+b$. The necessary ranges are $2\le a\le\min(h,\lfloor M/q\rfloor)$ and $1\le b\le h$, with opposite parities. The excluded value $b=0$ would make $m$ composite. The search matches $c_a c_b\equiv2\pmod q$, checks $m\le M$, sieves $m$ for primality and tests the remaining modulus $m$. The sieve reaches at least $\lfloor N/(\lfloor\sqrt[3]N\rfloor+1)\rfloor$, covering every such $m$.

To match these digits without division at each step, the code computes

$$
F_b=c_b h!=\prod_{i=1}^{b}(4i-2)\prod_{i=b+1}^{h}i\pmod q.
$$

One backward pass gives the suffix products. A forward pass matches $F_b$ with the targets $2(h!)^2/F_a$ by parity and residue. Hash collisions are resolved by exact equality. If the upper bound on $a$ is only 2 or 3, the code uses $c_2=6$ and $c_3=20$ directly. Each decomposition occurs once. A hit can belong only to its actual least prime.

### Integer arithmetic in the search

The search accepts $27\le N\le2\cdot10^{13}$. Cutoffs use integer roots. Primality uses sieving and trial division throughout. Timing and estimates of remaining work have no effect on a decision.

- **Digit products.** For an odd prime $r\mid n$ and $H=(r-1)/2$, the binomial product at $H\equiv-1/2\pmod r$ gives $c_d\equiv(-4)^d\binom Hd$. If $2d>H$, symmetry gives $c_d\equiv(-4)^{2d-H}c_{H-d}$. The code compares products of numerators and unit denominators modulo $r$.
- **Product bounds.** Each digit satisfies $d\le n/r$ after the trailing zero is removed. A residue times a factor at most $2d$ is below $2n$. The code fuses two factors only if $4d^2\le\lfloor(2^{64}-1)/r\rfloor$. The guard itself fits because $2d<r$. Reflection implies $r\le4d-1$, hence $r^2\le4n$, so the modular powers fit as well. For $r>2^{32}-1$ the final multiplication of two residues uses modular doubling.
- **Reduction and divisibility.** Put $L=2^{64}$. For odd $r>1$, $\lfloor(L-1)/r\rfloor=\lfloor L/r\rfloor$. Multiplication by this reciprocal followed by taking the high word underestimates $\lfloor x/r\rfloor$ by at most one for $0\le x<L$, so at most one further subtraction is needed. Separately, the trial division test uses a checked inverse $b$ with $br\equiv1\pmod L$. Then $r\mid x$ exactly when $(xb\bmod L)\le\lfloor(L-1)/r\rfloor$. In that range, multiplication back by $r$ cannot overflow.
- **Table sizes.** In the small branch $q\le27{,}144$. A split with $q^j\le\sqrt M<q^{j+1}$ exists since $M\ge q^2$. Its combined table sizes are at most $(q+1)\sqrt M+1<10^9$ throughout the supported range. The minimizing split therefore fits the 32-bit entry indices. Before the final cutoff, a candidate $u q^j+v$ is less than $2M$.

## Prime powers and the remaining assumptions

[`survivors.py`](../tools/survivors.py) sieves odd primes through $\lfloor\sqrt N\rfloor$ and multiplies repeatedly to enumerate powers with exponent $e\ge2$. Every such power passes the radical test, since its only nonzero digit in its own base is 1.

- For $p\ge5$, Wolstenholme's theorem and Jacobsthal's congruence give $C_1$ for $p^2,p^3$. For $e\ge4$, the larger cutoff forces $p\le2114$. Exact binomials at every eligible $p\ge5$ give $v_p(w(p)-1)=3$, preserved by the congruence $w(p^e)\equiv w(p)\pmod{p^6}$. At $p=3$, $w(3^e)\equiv10\pmod{243}$, so only 9 qualifies among composite powers.
- A prime power $p^e$, $p\ge5$, passing $C_2$ requires $w(p)\equiv1\pmod{p^4}$. [Booker, Hathi, Mossinghoff and Trudgian, Theorem 1.1](https://arxiv.org/pdf/2101.11157#page=4) restrict the eligible bases below $10^{11}$ to $16{,}843$ and $2{,}124{,}679$. This bound covers all bases here. The function `prime_residues()` independently evaluates $w(p)\equiv1+\lambda p^4\pmod{p^5}$ with $\lambda=3323$ and $1{,}624{,}374$, respectively. Both valuations are exactly 4. This leaves their squares for $C_2$ when in range and no powers for $C_3$. The stand-alone reconstruction takes the published list as input. For an independent check, the [short-interval scan](prime-scan.md) evaluates each prime base through 4,472,135. Its complete residue table has precisely the two indicated zeros for primes from 11 onwards. The smaller primes 5 and 7 fail the fourth-power test directly.

[`survivors.txt`](../evidence/survivors.txt) gives the counts by exponent and SHA-256 digests of the rows `p e n c1` in ascending base and exponent order, with decimal integers, single spaces, a final 0 or 1 for $C_1$ and an LF terminator. The optional [primecount](https://github.com/kimwalisch/primecount/releases/tag/v9.1) check computes $\pi(N)$ by both the Gourdon and Deleglise–Rivat algorithms. At even $N$ there are $N/2-\pi(N)$ odd composites. This checks the population independently of whether a program searched it correctly.

## Reproduction from the repository root

Use Python 3.11 or later with its standard library. The C++ programs require a 64-bit target and either GCC or Clang with 128-bit integer support, or MSVC x64. No downloaded search data are needed.

### Short checks

On x86-64 Linux, run

```sh
python3 -B tools/survivors.py
c++ -O3 -std=c++17 tools/mixed.cpp -o mixed
c++ -O3 -std=c++17 tools/test_mixed_arithmetic.cpp -o test_mixed_arithmetic
./test_mixed_arithmetic
python3 -B tools/test_mixed.py ./mixed
./mixed 1000000000
./mixed 10000000000
```

On Windows, use an x64 Native Tools command prompt.

```bat
python -B tools\survivors.py
cl /std:c++17 /EHsc /O2 /W4 /Fe:mixed.exe tools\mixed.cpp
cl /std:c++17 /EHsc /O2 /W4 /Fe:test_mixed_arithmetic.exe tools\test_mixed_arithmetic.cpp
test_mixed_arithmetic.exe
python -B tools\test_mixed.py mixed.exe
mixed.exe 1000000000
mixed.exe 10000000000
```

The optional population check takes `--primecount PATH` after `tools/survivors.py`. Expected reference points for the short checks are as follows.

| Check | Expected observation |
|---|---|
| Python scan through $10^7$ | 4,335,421 odd composites, 533 prime powers, the first eight mixed rows, 492 composite $C_1$ solutions and none for $C_2,C_3$ |
| [Arithmetic tests](../tools/test_mixed_arithmetic.cpp) | 2,800,000 reductions, 800,000 inverse divisibility tests and 46,158 local comparisons, including primes on both sides of $2^{32}$ |
| [Direct comparison](../tools/test_mixed.py) | 30 bounds, including prime cubes and endpoints around known hits, plus 26 work units at $10^5$ |
| Native search through $10^9$ and $10^{10}$ | The first eight mixed rows in each run, with 1,017,449 and 6,108,777 matches before factor tests, respectively |

The direct comparison evaluates the original binomial $w(n)$ by Lucas's theorem and factors odd integers independently. It checks both branches' pre-factor counts and the sorted mixed hits. A match before factor tests may be a pure power or may have a smaller divisor than the proposed $q$.

### Long search and checkpoint audit

Use a fresh output directory and choose a worker count appropriate to the machine. On Windows replace `python3` with `python` and `./mixed` with `mixed.exe`.

```sh
python3 -B tools/mixed_sweep.py --exe ./mixed --jobs 7 --limit 20000000000000 --output run
python3 -B tools/mixed_sweep.py --audit-only --limit 20000000000000 --output run
python3 -B tools/mixed_archive.py --pack run mixed-transcript.json.gz
python3 -B tools/mixed_archive.py mixed-transcript.json.gz
```

The [driver](../tools/mixed_sweep.py) schedules 3,192 work units over 227,646 odd least-prime candidates at the larger bound. It writes `manifest.json`, individual files under `units/` and `progress.json`. On Windows follow the console output. Holding the status file open can interrupt its atomic replacement. A resumed run rechecks every saved unit before scheduling the remainder. To resume after an interruption, wait for the previous driver to exit and run the first command again with the same executable, sources, limit and directory. A changed build needs a new directory. The packer creates a new archive and refuses to overwrite an existing one.

After all units have returned successfully, inspect `summary.json`. Compare `mixed` and `lower_mixed` with the nine $n$ values above. Restricting by $n\le10^{12}$ is valid because the predicate on $n$ is independent of the search bound. The work order mixes prime ranges, so partial progress establishes neither cutoff.

The audit checks source and schedule hashes, unit digests, prime counts by branch, each hit's least factor, absence of duplicate hits and the reconstructed totals. The [archive checker](../tools/mixed_archive.py) also recomputes the numbers of generated halves, the number of low digits scanned in the large branch and, for $q\le251$ in the small branch, the pre-factor match count by a separate digit recurrence tracking residue, parity and whether the prefix still equals the upper bound. Compare deterministic counts and sorted hits across builds. Raw output contains elapsed times, so transcript hashes can vary.

Checking a transcript tests its internal consistency. Independent replay requires running the search again. None of these execution checks certifies the C++ implementation in Lean.

## Provenance and limits of the comparison

Hughes describes separate largest-prime and smallest-prime pipelines. This implementation follows the second mathematical partition and uses exact trial division, a sieve and digit matching. It provides no replay of the first pipeline. It avoids inferring coverage from a population count alone.

The [repository snapshot](https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers/tree/c12885bb3a15a79cc8cd978071dbd9ab3bdbd083), [project page](https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers) and [proof blueprint](https://mathdiscoveries.org/blueprints/wolstenholme-converse-prime-powers) inspected on 18 December 2026 did not yield the original search code and compressed survivor lists. [Zenodo record 24739840](https://zenodo.org/records/24739840) supplied an older third-edition PDF. The [sixth-edition verification dossier](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-verification-dossier.pdf) records a digest for `verify_search.py`. The script itself was unavailable from the checked links, so the digest below is a reference value only.

| Item | SHA-256 |
|---|---|
| Sixth-edition paper, computed | `f2310508ac7a21fd665f6580c123ebbad05e297856dcda60ca4e1e59770155c9` |
| Verification dossier, computed | `a214b88e33ca54df5e65772e485deff888f11909c1adbdaf71f4fa3ea4334bb3` |
| `verify_search.py`, quoted from the dossier | `bd7e6d75d1806c83342912309194a00d15812adc222032063333a5c65fc626d9` |
