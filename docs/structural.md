# Structural tests for the converse of Wolstenholme’s theorem

18 December 2026. All theorem names below are in `WolstenholmeConversePrimePowers.Extension`. The entry point is `Extension/Structural.lean`. Write $B(n)=\binom{2n}{n}$ and $w(n)=B(n)/2$ for $n>0$. Condition $C_r(n)$ means $w(n)\equiv1\bmod n^r$.

**Main result.** For every $k\ge1$ there are infinitely many odd composites with $v_3(n)=k$ for which $w(n)$ agrees with 1 modulo $3^{3k-1}$ but disagrees modulo $3^{3k}$. Thus they fail $C_3$ at the last required ternary digit. There are also infinitely many odd composites at each such $k$ passing the entire local $3^{3k}$ test. This second assertion makes no claim about the other prime factors of $n$.

The independent obstructions below also exclude all positive $n$ with exactly three ternary ones whenever $9\mid n^r$, and entire families near half a prime power. These are unbounded cofactor statements. They do not prove the full converse or rely on a finite search cutoff.

## 1. Separating arbitrary digit blocks

**`centralBinom_blocks`.** For a prime $p$, $\ell\ge0$, precision $E\ge1$ and nonnegative $x,b$, suppose
$$p^{\ell+E}\mid x,\qquad 0\le b<p^{\ell+1}.$$
Then
$$B(x+b)\equiv B(x)B(b)\pmod {p^E}.$$
The lower block occupies at most $\ell+1$ places. There are at least $E-1$ intervening zeros. The theorem includes $p=2$ and permits carries inside either block.

**Proof.** If $1\le i<p^{\ell+1}$, the integer $i$ has at most $\ell$ factors of $p$. The identity
$$i\binom{x+i-1}{i}=x\binom{x+i-1}{i-1}$$
therefore gives $p^E\mid\binom{x+i-1}i$. Pascal's recurrence gives $\binom{x+b}b\equiv1\bmod p^E$. Exact factorial cancellation gives
$$B(x+b)\binom{x+b}b^2=B(x)B(b)\binom{2x+2b}{2b}.$$
If $2b<p^{\ell+1}$, apply the first observation to $2x,2b$. Otherwise $2b<p^{\ell+2}$ gives precision $E-1$, and doubling $b$ carries across the cut $\ell+1$. Kummer's theorem in Mathlib (`Nat.factorization_choose'`) supplies the missing factor $p\mid B(b)$. This avoids cancellation of a nonunit.

**Sharpness.** For every odd prime $p$ and $j\ge1$, taking $x=p^j$, $b=1$ fails modulo $p^{j+1}$ with one fewer intervening zero. Indeed
$$(x+1)(B(x+1)-2B(x))=2x B(x),\qquad B(p^j)\equiv2\bmod p.$$
The difference has exactly $j$ factors of $p$. See `centralBinom_gap_sharp`. For instance $B(6)-2B(5)=420\equiv20\bmod25$.

### Applying the separation to Wolstenholme's test

Let $p$ be odd, $\delta=1$ if $p=3$ and $\delta=0$ otherwise. Suppose
$$d\le k,\quad E+\delta\le3(d+1),\quad b<p^{\ell+1},\quad g\ge\ell+E.$$
For $n=(a p^g+b)p^k$, `centralBinom_two_blocks` proves
$$B(n)\equiv B(a p^d) B(b p^d)\pmod {p^E}.$$
Iterating Hughes’s `lemmaA` and `lemmaA_three` first removes all but $d$ powers of $p$. Every discarded step has at least $E$ digits of precision. The previous theorem then separates the two blocks at cut $\ell+d+1$, and the same truncation removes $g$ powers from the upper block. Zero blocks are handled separately.

For $n>0$ and $E\le kr$, `passesC_two_blocks` gives the necessary condition $B(a p^d)B(b p^d)\equiv2\bmod p^E$. For $p\ge5$, $1\le E\le3$, and $a,b>0$, set $d=0$ to get the fixed nonzero integer test
$$p^E\mid 2w(a)w(b)-1.$$
This is `two_blocks_dvd`. The integer on the right is independent of $g,k,p$. Its positivity follows from $w(a),w(b)\ge1$.

* **Digits 1 and 2.** For any odd prime, $g\ge2$ and $k,r\ge1$, either arrangement $n=(2p^g+1)p^k$ or $n=(p^g+2)p^k$ requires $p=5$ and $k=r=1$ to pass. The product is $12$, so $p\mid10$ and $25\nmid10$. The remaining case is only a local possibility. See `passesC_digits_one_two`.
* **A cubic obstruction.** For $g\ge5$, $k\ge0$, `five_cube_residue` gives $w((26\cdot5^g+31)5^k)\equiv76\bmod125$. Here $B(26)B(31)\equiv27\bmod125$. Since $76\equiv1\bmod25$, the square local test misses every member. `not_passesC_five_cube` excludes the entire family for $kr\ge3$. The least cofactor is $81\,281$.
* **Arbitrarily many blocks.** Define $M_0=0$ and $M_{j+1}=M_jp^g+a$. Under the same inequalities with $a$ the lower block, `centralBinom_copies` proves $B(M_jp^k)\equiv B(a p^d)^j\bmod p^E$ by induction.

## 2. Which residues can survive at 3?

Take
$$M_j(g)=1+3^g+\cdots+3^{(j-1)g},\qquad n=3^k M_j(g).$$
For $j\ge3$ odd and $g\ge1$ this is an odd composite when $k\ge1$, and $M_j(g)\equiv1\bmod3$. For fixed $j$, the cofactor increases strictly with $g$. The Lean theorems `unbounded_ternary_targets` and `unbounded_ternary_last_digit` also give a direct formulation with a bound $N$. Choose $g=N+3k$. Then $n\ge M_j(g)>3^g> N$, $n$ is odd and composite, $3^k\mid n$, and $3^{k+1}\nmid n$.

**`sparse_ternary_full_local`.** Fix $k\ge1$ and any $y\equiv1\bmod3$. There exists an odd $j=2t+3$, depending on $k,y$ alone, such that every $g\ge3k$ gives
$$w(3^k M_j(g))\equiv y\pmod {3^{3k}}.$$
Taking $y=1$ yields full local survivors. Taking $y=1+3^{3k-1}$ yields `sparse_ternary_last_digit`, the global $C_3$ exclusions announced above. The latter family passes the **local** tests modulo $3^k$ and $3^{2k}$. Other prime factors may obstruct $C_1$ or $C_2$ earlier.

**Proof.** Apply the repeated-block formula with $p=3$, $a=1$, $d=k$, $E=3k$. Let $u=B(3^k)$. Hughes’s reduction modulo 9 implies $u\equiv2\bmod9$. For every $i\ge0$,
$$(u^2)^{3^i}\equiv1+3^{i+1}\pmod {3^{i+2}}.$$
The base is $u^2\equiv4\bmod9$. Cubing gives the induction step by the binomial theorem. Starting with exponent 3 modulo 3, suppose $A=u^{2t+3}\equiv 2y\bmod 3^{i+1}$. Write $2y-A=3^{i+1}z$. Increase $t$ by $h3^i$ with $h\in\{0,1,2\}$ chosen so $2h\equiv z\bmod3$. This multiplies $A$ by $1+h3^{i+1}$ modulo $3^{i+2}$ and corrects the next digit since $A\equiv2\bmod3$. This proves `ternary_power_surjective`. Cancel 2 to obtain the target for $w$. The exponent construction is independent of the spacing.

More generally `sparse_ternary_exact_failure` gives, for each $e\ge1$, a single odd $j\ge3$ working simultaneously for every $g\ge e+1$, $k\ge e$, and $kr\ge e+1$. Then $v_3(w(n)-1)=e$ and $C_r(n)$ fails. In particular even $C_1$ can first fail at arbitrarily high local precision.

### Concrete checks of the lifting step

| Exact exponent $k$ of 3 | Minimum $g$ | First odd $j\ge3$ giving $w\equiv1+3^{3k-1}$ | First odd $j\ge3$ giving $w\equiv1$ |
|---:|---:|---:|---:|
| 1 | 3 | 19 | 13 |
| 2 | 6 | 175 | 13 |
| 3 | 9 | 9247 | 4873 |

Here the modulus is $3^{3k}$. The entries were computed separately by enumerating odd exponents of $B(3^k)$ modulo that power. At $k=1,2$ I also evaluated $w$ on the actual inputs at $g=3k$ and $3k+1$ using factorial units. The eight residues matched. The table records experiments. The existence theorem is independent of them.

## 3. A complete test modulo 9 and three ternary ones

For positive $n$, let $s$ count the ones in base 3 and let $A$ count adjacent pairs of ones, including overlaps. Then `w_mod_nine_iff_digits` gives the equivalence
$$w(n)\equiv1\bmod9\quad\Longleftrightarrow\quad
\text{no ternary digit is 2 and }\ s+2A\equiv1\bmod6.$$

Indeed $B(3a)\equiv B(a)\bmod9$. The central recurrence gives
$$(3a+1)B(3a+1)=2(6a+1) B(3a).$$
Since $(3a+1)^2\equiv6a+1\bmod9$ and $3a+1$ is a unit, the added factor for a one is $2(3a+1)$. On a word with no two this is 2 or 8 according as the next digit is zero or one. Thus $B(n)\equiv2^{s+2A}\bmod9$. A digit 2 forces divisibility by 3 via the same recurrence. Finally 2 has order six modulo 9.

**`not_passesC_of_ternary_count_three`.** Suppose $9\mid n^r$ and the ternary expansion contains exactly three ones. Then $C_r(n)$ fails. A two anywhere already excludes the candidate. Otherwise the only possibility is $A=2$, hence $n=13\cdot3^j$ with $j\ge1$. For $jr\ge4$, Hughes's reduction modulo 243 gives $w(n)\equiv w(39)\equiv28\bmod81$. For $jr<4$ one has $j=1,2,3$ and the residues modulo 13 are respectively $10,0,6$. These small values follow from factorial identities in Lean. No cofactor table is imported.

The example $333=(110100)_3$ passes the carry test and gives $s=3,A=1$, hence $w(333)\equiv7\bmod9$. The converse implication from the local condition alone is false. For $39=(1110)_3$ one has $s=3,A=2$ and $w(39)\equiv1\bmod9$, but $w(39)\equiv10\bmod13$.

## 4. Reflection at the midpoint

For any prime $p$ with $2(m+t)+1=p^b$, `centralBinom_endpoint_all` gives
$$16^t B(m)\equiv(-1)^{m+t}B(t)\pmod p.$$
There is no bound $t<p$. For $b>0$ the displayed equation already forces odd $p$.

For a one-digit deficit, Pascal's identity and $p\mid\binom{p^b}{j}$ for $0<j<p^b$ give $\binom{p^b-1}{j}\equiv(-1)^j$. The central recurrence then reflects the midpoint by one position at a time. In the step $t=s+1$, the congruence $2(m+t)+1\equiv0$ gives $(2s+1)B(m+1)\equiv8(s+1)B(m)$. Combine this with $(s+1)B(s+1)=2(2s+1)B(s)$ and cancel $s+1$ only when $s+1<p$. For arbitrary $t$, the low digits of $m,t$ either sum to $(p-1)/2$ or both exceed it. In the latter case both central coefficients vanish modulo $p$. In the former, Lucas splits each coefficient, the upper digits satisfy the same midpoint relation at $b-1$, and Fermat's congruence recombines the sign and $16^t$.

For $m,k,r\ge1$, $C_r(m p^k)$ forces $B(m)\equiv2\bmod p$. Consequently
$$2\cdot16^t\equiv(-1)^{m+t}B(t)\pmod p,\qquad
p\mid4\cdot256^t-B(t)^2.$$
These are `endpoint_obstruction_all` and `endpoint_dvd_all`. For each fixed $t$ the second integer is positive since $B(t)\le4^t$. It restricts $p$ to a finite set even when $b,k$ grow.

* If $2m+1=p^b$, every $p\ge5$ is excluded at every $k,r\ge1$.
* If $2m+3=p^b$, every $p\ge7$ is excluded at every $k,r\ge1$. Squaring first leaves $p=17$ in this range. But $17^b\equiv1\bmod4$, so the sign is positive and $32\not\equiv2\bmod17$. The threshold matters for the stated unrestricted family, since $p=5$ and $b=m=k=r=1$ gives the prime 5.

## 5. Exploratory calculations outside Lean

**Computational evidence.** The finite checks below are reproduced by the linked Python program. They are outside the Lean build. No Lean theorem assumes them. For $r\in\{1,2,3\}$, let $s$ count the ternary ones of $n>0$. Each row gives a sufficient condition for failure of $C_r(n)$.

| $s$ | Required divisibility of $n^r$ | First finite list of cofactors | First empty local list | Additional Lucas checks |
|---:|---:|---:|---:|---:|
| 5 | $3^5\mid n^r$ | 10 at precision 5 | 7 | 16 |
| 7 | $3^9\mid n^r$ | 18 at precision 9 | 14 | 50 |
| 9 | $3^{19}\mid n^r$ | 5 at precision 19 | 21 | 7 |

For example, the cubic test fails for every number with five ternary ones divisible by 9, seven ternary ones divisible by 27, or nine ternary ones divisible by $3^7$. Additional twos are permitted because they already contradict the modulo-9 criterion.

**Why finite lists suffice.** After removing any word with a two, write $n=3^k m$, $3\nmid m$. Specify the $s$ ones of $m$ by $s-1$ positive gaps, from the most significant digit downwards. Starting at 1, each gap $g$ replaces $a$ by $3^g a+1$. The last one is at position zero. At precision $E$ consider only candidates with $kr\ge E$. The following reductions preserve $w(n)\bmod 3^E$.

1. Replace $k$ by $d_E=\max(1,\lfloor E/3\rfloor)$. Indeed $k\ge d_E$ for these candidates because $r\le3$, and $E+1\le3(d_E+1)$. Apply `w_truncate`.
2. Replace each gap $g$ by $\min(g,E)$. For one such gap let the highest one of the lower block be at position $h$ in $m$, so $m=a3^{h+g}+b$ with $b<3^{h+1}$. When $g\ge E$, `centralBinom_two_blocks` gives the same product for every such $g$, with $\ell=h$ and $d=d_E$. The identity still applies after changing other gaps. Cancel the unit 2 modulo $3^E$.
3. At precision one every gap is represented by 1. A surviving value $E-1$ at the previous level can become $E-1$ or $E$. Smaller gaps are unchanged. Any genuine candidate maps to a retained word at every level up to $kr$, by the two reductions and reduction of congruences to lower precision. Discarding a failed word is therefore sound.
4. At the first finite level $S$ in the table, no surviving word has a gap equal to $S$. Thus the remaining cofactors are exact, with no unspecified longer gaps. At the empty level $T$ no solution with $kr\ge T$ is possible. For the finite range $S\le kr<T$ the program evaluates the required local condition at 3 and tests the remaining cases at a certified prime $q\mid m$. It verifies primality by trial division and evaluates $B(n)\bmod q$ by Lucas. A residue other than 2 contradicts $C_r(n)$.

**Modular arithmetic used by the program.** For these words, doubling $n$ has no ternary carry, so $B(n)$ has valuation zero at 3. Remove factors of 3 from factorials recursively. For each quotient $a$, the contribution from indices not divisible by 3 is the product of those indices up to $a$. Set $M=3^E$, $W=3^{\lceil E/2\rceil}$, and write $a=qW+b$. Let $U_b$ and $S_b$ be the product modulo $M$ and the sum of inverses modulo $W$ over $1\le i\le b$, $3\nmid i$. The contribution is
$U_W^q U_b (1+qW S_b)\pmod M.$
All cross terms contain $W^2$ and vanish. A full block has $S_W=0$ by pairing $i$ and $W-i$. The program repeats this calculation at $\lfloor a/3\rfloor$ until zero. As a cross-check, this implementation agreed with exact binomials at all 3,675 pairs consisting of a positive carry-free ternary integer at most 2,500 and a precision from 1 through 21.

**Reproduction.** Run `python -B tools/ternary.py` with assertions enabled. A saved small divisor is checked for divisibility and primality before use.

The program produced the following counts, in order of increasing precision starting at 1. The final integer on each line counts the other-prime checks.

```text
5 [1, 5, 13, 12, 10, 2, 0] 16
7 [1, 22, 78, 131, 272, 293, 218, 69, 18, 4, 2, 1, 1, 0] 50
9 [1, 85, 754, 2393, 3878, 5864, 7239, 5093, 3386, 2065, 1117, 561, 302, 145, 100, 29, 15, 9, 5, 1, 0] 7
```

These are sufficient thresholds. The calculation does not establish optimality or exclude words with fewer factors of 3 than required in the table.

## 6. Checks and provenance

**Scope and prior work.** This is a separate derivation and Lean extension of [Hughes's formulation](https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers). The upstream source already contains Kummer and Lucas tests modulo a prime. Prime-power digit formulas have a broader history, including [Granville, Theorem 1](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/node2.html). No priority claim is made for a general binomial digit formula. The Lean derivation uses the exact factorial identity, Mathlib's Kummer and Lucas statements, and Hughes's elementary prime-power reductions. It does not import Hughes's compiled cofactor searches or use an external hypothesis on Wolstenholme primes.

**Exploratory log, 18 December 2026.**

1. Read `Defs`, `Basic`, `Families`, `PrimePowers` and `Prefilter`. The no-carry condition alone was already present. The first target became higher precision with an unbounded cofactor.
2. Derived the binomial shift and factorial joining identity. The initial hypothesis $2b<p^{\ell+1}$ was unnecessarily strong. A carry restores one lost factor at the boundary. Tested all tuples with $p\in\{2,3,5,7,11,13,17,19,23\}$, $0\le\ell\le5$, $1\le E\le7$, $x=a p^{\ell+E}$, $1\le a\le8$, $0\le b<p^{\ell+1}$ and $x+b\le4000$. All 46,077 exact binomial comparisons agreed. A shorter gap failed for $p=3,5,7$ at each $E=2,3,4$. The proof of sharpness generalizes these examples.
3. Searched positive block pairs $a,b<100$ for odd cofactors coprime to $p$, sorting by $a+b$ and testing $B(a)B(b)-2$ at consecutive powers of $p$. At $p=5$ the pair $(26,31)$ passed modulo 25 and failed modulo 125. Independent unit-factorial checks on the actual inputs at $g=5,6$ and $k=0,1$ all gave 76 modulo 125.
4. Checked the mod-9 equivalence at every $1\le n\le20\,000$ via the exact recurrence $w(n)=(4n-2)w(n-1)/n$, starting at $w(1)=1$. Tested reflection on all 12,502 complementary pairs with odd prime $p\le41$, $b\ge1$, $(p^b-1)/2\le2500$. Both checks agreed throughout.
5. For $1\le e\le8$ and $u=B(3^e)$, the powers $u^{2t+3}/2$ for $0\le t<3^e$ covered exactly the $3^e$ classes congruent to 1 modulo 3 at precision $3^{e+1}$. The formal proof uses induction, without this enumeration. The separate large-input checks above use a recursive factorial with multiples of 3 removed, tracking their valuation and multiplying the remaining units in full periods modulo $3^{3k}$.
6. A second direct binomial comparison gave 17,784 agreements for the two-block truncation. The loops used $p=3,5,7,11,13,17,19$, $0\le d\le k\le5$, $1\le E\le3(d+1)-\delta$, $E\le g\le9$, $1\le a\le5$, $0\le b<\min(p^{g-E+1},50)$, $n\le4000$. Dropping the loss at 3 would wrongly give $B(3)\equiv B(1)\bmod27$, whereas $20\not\equiv2$. Extending the unshifted $d=0$ version automatically to $E=4$ fails at $p=5$ since $252\not\equiv2\bmod625$.
7. Initial builds caught an incorrect argument to a positivity lemma, a rewrite affecting the modulus instead of the exponent, and a mismatch between equivalent natural-number inequalities, and an implicit argument supplied explicitly in the unboundedness proof. These were fixed at the source. The formal source targets Lean 4.35.0.


See the [build instructions](../README.md) for a fresh replay and the [research log](../RESEARCH_LOG.md) for the status of the structural results.
