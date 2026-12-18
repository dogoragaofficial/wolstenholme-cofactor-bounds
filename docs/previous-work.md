# Appendix · Previous work and scope of the results

*Literature reviewed through 18 December 2026. The theorem letters refer to the [accompanying paper](../paper/Cofactors.pdf).*

Two distinctions matter for the comparison. A bound on the **cofactor** covers arbitrarily large integers. A bound on the **number of ones** prescribes the exact weight of a digit expansion, even when the positions of those ones are arbitrarily far apart.

Write $B(n)=\binom{2n}{n}$, $w(n)=B(n)/2=\binom{2n-1}{n-1}$ for $n>0$, and $D_n=w(n)-1$. For $n\ge2$ let $C_r(n)$ mean $n^r\mid D_n$. The implication $C_3\Rightarrow C_2\Rightarrow C_1$ makes exclusion at the first power the strongest of these three exclusions.

| Question | Closest established result | Scope of this paper |
|---|---|---|
| Which bounded cofactors can pass? | Hughes, Theorem 1, through 140. Helou and Terjanian report cube-factor data through 149. | Theorem A extends the classification at all three moduli and all exponents. The list of further checked rows is explicit. |
| Which sparse digit patterns can pass? | Prime-power Lucas formulas, the scaling and adjoining-digit formulas of Helou and Terjanian, and the ternary run criterion of Krattenthaler and Müller. | Theorem B reduces the cubic calculation to two counts and rules out weights 5 and 15 for $p\ge5$ when $kr\ge3$. |
| Which residues occur? | Berend and Harmse prove infinite occurrence of every residue modulo every odd prime power for unrestricted indices. | Theorems C and D fix the alphabet, weight and lowest occupied position. The cubic thresholds are exact. The higher-precision bounds are sufficient. |

No claim of priority follows from this comparison. The unrestricted converse of Wolstenholme’s theorem remains open.

## 1. Bounded cofactors and the first-power condition

### Hughes’s theorem and the three different bounds

Tyler B. Hughes’s [edition 6, 13 December 2026](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-paper.pdf) is the immediate predecessor. Its [result record](https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers) identifies the paper as a preprint. The [pinned Lean source](https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers/blob/c12885bb3a15a79cc8cd978071dbd9ab3bdbd083/WolstenholmeConversePrimePowers/External.lean#L154) gives the precise quantifiers.

* **Cofactor bound.** Theorem 1, p. 1, concerns an integer $n$ having some prime divisor $p$ with $2\le m=n/p^{v_p(n)}\le140$. The only $C_1$ solution there is $27173=29\cdot937$. No integer in the range passes $C_2$ or $C_3$. This is an unconditional theorem. It allows $p<m$, and one integer can have several eligible representations.
* **Base-prime bound.** Corollary 2 concerns pure prime powers, whose reduced cofactor is 1. Its specialization uses the classification of Wolstenholme primes below $10^{11}$ reported by [Booker, Hathi, Mossinghoff and Trudgian, Theorem 1.1, p. 4](https://arxiv.org/pdf/2101.11157#page=4). That search identifies $16843$ and $2124679$. The bounded-cofactor proof is independent of this input.
* **Integer bound.** Hughes’s §5, Lemma 44 and Proposition 45, distinguishes a proved prefilter from an external enumeration through $2\cdot10^{13}$. No finite cutoff on $n$ exhausts even one family $mp^k$ with unrestricted $k$. The [baseline replay](../tools/baseline.py) separately checks the original cofactor data and selected search inputs.

The [extended theorem](../Extension/Beyond.lean) retains Hughes’s conclusion through $m=226$ with unbounded $p$ and $k$. Through 250 the [supplementary table](../Extension/Extra.lean) leaves seven gaps at $227,231,235,237,243,245,249$. A gap marks a missing complete certificate for that row. It does not indicate a surviving counterexample.

### What was already known past 140

[Helou and Terjanian, *On Wolstenholme’s theorem and its converse*](https://www.sciencedirect.com/science/article/pii/S0022314X07001771), *Journal of Number Theory* **128** (2008), 475–499, [DOI](https://doi.org/10.1016/j.jnt.2007.06.008), use the label (CW) for a composite **failing** $C_3$. The following locations are particularly relevant.

* Proposition 4 and its Corollary 1, pp. 492–493, imply stabilization at precision $p^3$ for $p\ge5$ and at precision 9 for $p=3$. Thus $C_r(mp^k)$ forces $p^{\min(kr,3)}\mid D_m$ for $p\ge5$. Compare Hughes, Lemma 24 and Proposition 28. Removing every factor of $p$ does not generally preserve precision $p^{3k}$. Hughes’s Proposition 25 gives $w(50)\equiv14253\pmod{5^6}$ whereas $w(2)=3$.
* Proposition 5, p. 496, already excludes $C_3(mp^k)$ whenever $p\ge5$ and $p^3\nmid D_m$. The case $m<p<2m$ fails even at the first power for odd $p$. Proposition 6 and Note 3, p. 497, exclude every even $n>2$ from $C_1$.
* In Remark 12, p. 497, the authors report factoring $D_m$ for **every** $2\le m\le149$. Their cube divisors occur at the base prime of a prime power with base at least 5, or at 3 for $m=39,117$. The paragraph gives a computational report without a full factor table.

For $141\le m\le149$ and $p\ge5$ with $p\nmid m$, that report and the divisibility condition already exclude $C_3$ for all $k$, $C_2$ for $k\ge2$ and $C_1$ for $k\ge3$. The remaining cases include $C_1$ at $k=1,2$ and $C_2$ at $k=1$. Cube divisibility alone cannot dispose of them. The [separate proof for 141](../Extension/Small141.lean) verifies six distinct prime factors of $D_{141}$ and rules out the first powers by a ternary carry. It also permits $p\mid141$. This independently establishes the mathematical claim. No separate text of a proposed proof for 141 was available for a line-by-line comparison.

[Hussein, *A note on the converse of Wolstenholme’s theorem*, Proposition 1 and Corollary 1, p. 2](https://math.colgate.edu/~integers/s94/s94.pdf#page=2), gives a larger region at individual primes. If $p^a<m<p^{a+1}<2m$ for odd $p$, then doubling $m$ produces a carry and every $mp^k$ with $k\ge1$ fails $C_1$. Taking $p=3$, $a=4$ covers **all** $122\le m\le242$. For those rows, the work at 3 reproduces a known exclusion.

### Overlap after changing the chosen prime

A second source of overlap is easy to miss. In $141\le m\le200$ there are 29 pairs with $5\le p<m$, $p$ prime, $p\nmid m$ and $p\mid D_m$. Twenty have odd $m$. Of these, 15 integers $mp$ already have **another** reduced cofactor at most 140. For the other five the following witnesses suffice. The digit in position $i$ of $mp$ in base $q$ is $d$, where $q\mid m$ and $2d\ge q$. Positions start at zero.

| $m$ | $p$ | $q$ | $i$ | $d$ |
|---:|---:|---:|---:|---:|
| 143 | 67 | 11 | 3 | 7 |
| 145 | 97 | 5 | 1 | 3 |
| 145 | 113 | 29 | 2 | 19 |
| 175 | 139 | 5 | 2 | 3 |
| 195 | 179 | 3 | 2 | 2 |

These counts follow by enumerating the indicated primes, testing the exact binomial coefficient and minimizing $mp/q^{v_q(mp)}$ over prime divisors $q$. The sole square hit among the 29 pairs is $(169,7)$, with $D_{169}\equiv147\pmod{343}$. At $k=2$ the integer $8281=49\cdot13^2$ is already covered at cofactor 49. The [small-prime proof](../Extension/Small.lean) handles its range directly.

**The same overlap check through 250.** Counting all 47 small-prime triples, including even cofactors, the base 3 and the square case, gives 18 parity exclusions, 19 applications of Hughes after changing the prime and ten further carries. This ordering assigns each triple just one reason. Among the 27 cases with odd $m$, $p\ge5$ and $k=1$, the split is 17 and ten. At $m=247,p=3,k=1$, removing 13 from 741 leaves 57. At $m=169,p=7,k=2$, removing all copies of 13 leaves 49. The [exact script](../tools/overlap.py) reconstructs the candidate set and the [witness list](../evidence/overlap.txt) records every reduction. For $p>2m$ any change from $p$ to another prime leaves a cofactor divisible by $p>140$, so this shortcut cannot handle the large-prime branch of the added rows.

For $p>m\ge2$, a first-power solution requires $p>2m$. By the Chinese remainder theorem the exact test then becomes

$$
C_1(mp)\quad\Longleftrightarrow\quad p\mid D_m\quad\text{and}\quad w(mp)\equiv1\pmod m.
$$

One bad prime divisor of $m$ suffices for rejection. Passing at every prime divisor can miss a prime power, as $w(333)\equiv7\pmod9$ illustrates. The [large-prime checker](../Extension/Large.lean) certifies the factor product and the primality of its factors. For each factor above $2m$ it also checks multiplicity one and a rejecting witness. Multiplicity one removes all larger exponents.

### Other nearby classifications

[McIntosh, §§3–4, pp. 384–387](https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7144.pdf#page=4), records mixed examples, carry restrictions and prime-power tests. The examples $2001341=787\cdot2543$ and $16024189487=69239\cdot231433$ show why a blanket extension to every cofactor would fail. See also [Trevisan and Weber, Theorems 1–4, pp. 278–281](https://cdn.sbm.org.br/wp-content/uploads/sites/15/2021/08/21-16.pdf#page=4), for early reductions.

[Broughan, Luca and Shparlinski, Theorem 1, Lemma 5 and §3.1, equation (8)](https://math.colgate.edu/~integers/k41/k41.pdf#page=6), give a density-zero bound for composite first-power solutions and use products over possible cofactors. This does not classify the individual exceptions. For distinct primes $p,q\ge5$, [Hussein, Proposition 2.1, pp. 3–4](https://arxiv.org/pdf/1802.01909v3#page=3), following Helou and Terjanian, gives reciprocal divisibility conditions for $C_r(pq)$, $1\le r\le3$. The range through 200 in §3 of that preprint concerns a derivative at a modular root for prime inputs. It does not establish a bounded-cofactor theorem.

## 2. From digit formulas to fixed weight

For an odd prime $p$, write $m=\sum_{i=0}^t p^{x_i}$ with $0=x_0<x_1<\cdots<x_t$. Its weight is $s=t+1$. The shift $k\ge0$ is fixed, so the lowest occupied position of $mp^k$ is $k$. A lift at precision $E$ is any residue modulo $p^E$ congruent to $2^t$ modulo $p$. This first digit follows from Lucas’s theorem because doubling has no carries.

### Established formulas and their specializations

Prime-power window formulas go back to [Davis and Webb](https://doi.org/10.1016/S0195-6698(13)80122-9) and [Granville, Theorem 1, equation (3)](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville.pdf#page=2). See also [Barat and Grabner, Theorem 3, p. 3](https://www.math.tugraz.at/~grabner/Publications/Binomial-spatial.pdf#page=3). These formulas account for carries and overlapping digit windows. Dependence on three consecutive digits at cubic precision is therefore expected.

[Rowland, *Lucas’ theorem modulo* $p^2$, Theorem 4, p. 6](https://arxiv.org/pdf/2006.11701#page=6), gives $B(pu+1)\equiv2B(u)(1+pu)\pmod{p^2}$ for odd primes. If $A$ counts pairs of ones one position apart, iteration gives $w(mp^k)\equiv2^t(1+pA)\pmod{p^2}$. All $A=0,\ldots,t$ are possible. Only $A=t$ forces the consecutive word. This already gives the sharp square thresholds $s=p$ for coverage and $s=p+1$ for infinite coverage.

At cubic precision the closest antecedent is Helou and Terjanian, Remark 10, pp. 495–496. It gives the exact quotient $w(pu+1)/w(pu)=2(1+2pu)/(1+pu)$ for $u>0$ and its expansion. See also [Kumar, Proposition 4.1, p. 10](https://arxiv.org/pdf/2610.25248#page=10), for a general factorial decomposition. At $p\ge5$ the two low digits $d,e$ of the tail $u$ contribute $1+pd+p^2(e-d)$ after removing a factor of 2. Summing these corrections and their cross terms gives the [two-count formula](../Extension/Ones.lean)

$$
w(mp^k)\equiv2^t\left[1+pA+p^2\left(H-A+\binom{A}{2}\right)\right]\pmod{p^3},
$$

where $H$ counts pairs at distance two, including the endpoints of $111$. The [weight exclusions](../Extension/Obstruction.lean) use the full expression. For $s=5$ one needs $p\mid 2^4-1=3\cdot5$. The only eligible prime is 5, which would require $(A,H)=(2,4)$. A positive $A$ forces $H<t$. For $s=15$, the factorization $2^{14}-1=3\cdot43\cdot127$ leaves 43 and 127. The required least nonnegative residues of the counts are $(6,18)$ and $(125,124)$ respectively, beyond the feasible region. Both arguments require $kr\ge3$ to force the cubic local test from $C_r$.

### What changes at 3

[Krattenthaler and Müller, *Generalised Apéry numbers modulo 9*, Corollary 32(ii), pp. 19–20](https://arxiv.org/pdf/1401.1444#page=19), already give the exact ternary criterion for $B(n)\equiv2\pmod9$. The expansion has no twos, the number $s$ of ones is odd and the number of maximal runs of ones is 1 modulo 3. Since this last count is $s-A$, the [criterion in terms of adjacent pairs](../Extension/StructuralTernary.lean) is equivalent. With three ones and $9\mid n^r$, a putative pass must have one run, so $n=13\cdot3^j$ with $j\ge1$. Hughes’s theorem at cofactor 13 then excludes it.

At the next digit, Helou and Terjanian, Proposition 4(2), p. 492, gives $B(3u)\equiv B(u)(1+9u)\pmod{27}$. See also [Krattenthaler and Müller, Theorem 32, p. 35](https://arxiv.org/pdf/1308.2856#page=35), for a generating series modulo 27. The [ternary formula](../Extension/TernaryFormula.lean) adds $2^t\cdot9(t+\mathbf{1}_{k>0})$ to the displayed cubic expression at $p=3$. At fixed $t,k$ this translates all permitted lifts by the same amount. Omitting it would give 17 in place of $w(4)\equiv8\pmod{27}$.

### From the coefficients to the thresholds

The combinatorial step determines all possible pairs at a prescribed weight. For $A=a=0$ the interval for $H$ is $[0,t]$. For $a>0$ it is $[\max(0,2a-t-1),t-1]$. Requiring at least one gap of length three or more lowers each upper endpoint by one. Such a gap may grow indefinitely. The [pair construction](../Extension/PairBounds.lean) realizes each permitted integer.

Modulo $p^2$, the residue determines $a\bmod p$. At fixed $a$, consecutive $H$ give consecutive steps of size $2^tp^2$ modulo $p^3$. A larger representative $a+jp$ can occur only when the least representative already covers its entire class with an extensible gap. Thus the shortest interval suffices to determine both [exact cubic thresholds](../Extension/TernarySpectrum.lean). Every lift occurs if and only if $s\ge(3p-1)/2$. Every lift occurs infinitely often if and only if $s\ge(3p+1)/2$.

Endpoint multiplicities require care. At the first coverage weight for $p\ge5$, a single lift has finitely many representatives, exactly $(p+1)/2$. At $p=3$ there are **two** such lifts at weight four. The distinction follows by counting the words at the upper endpoints. It is separate from the two formal threshold equivalences.

## 3. Occurrence, separation and lifting

### Unrestricted occurrence and the role of a shift

[Berend and Harmse, *On some arithmetical properties of middle binomial coefficients*, Theorem 1.1, p. 31](https://matwbn.icm.edu.pl/ksiazki/aa/aa84/aa8413.pdf#page=1), *Acta Arithmetica* **84** (1998), 31–41, [DOI](https://doi.org/10.4064/aa-84-1-31-41), prove that every residue modulo every odd prime power occurs infinitely often among $B(n)$. Multiplication by the inverse of 2 gives the corresponding assertion for $w(n)$. Their Theorem 2.2, equation (2.2), and Proposition 2.1 on p. 34 give the window and stabilization tools used in the proof. The argument on pp. 36–38 varies the number of copies of a block.

There is a shift issue in the [display at the top of p. 38](https://matwbn.icm.edu.pl/ksiazki/aa/aa84/aa8413.pdf#page=8). For $u\ge1$ copies of $a<p^d$ at stride $g=E+d$, write $n=\sum_{i=0}^{u-1}p^{ig}a$. The unshifted power $B(a)^u$ can give the wrong answer. Take $a=d=1$, $u=2$. In each row $B(1)=2$ is a primitive root modulo $p^2$, as required in that step.

| $p$ | $E$ | $n$ | $B(n)\bmod p^E$ | $B(1)^2\bmod p^E$ |
|---:|---:|---:|---:|---:|
| 3 | 3 | 82 | 13 | 4 |
| 5 | 4 | 3126 | 504 | 4 |

The [shifted product and both checks](../Extension/Shift.lean) give the repair

$$
B(n)\equiv B(a)B(ap^E)^{u-1}\pmod{p^E}.
$$

Only the lowest block is unshifted. For $E\ge2$ the factor $G=B(ap^E)$ agrees with $B(a)$ modulo $p^2$, so it too generates the units modulo $p^E$ if $B(a)$ generates them modulo $p^2$. Choose $u-1$ so $G^{u-1}$ supplies the desired quotient by $B(a)$. Adding multiples of the order gives infinitely many such choices.

The repair preserves the published occurrence result. More generally one may keep any fixed low block $b$ with $B(b)$ a unit and append shifted primitive blocks above it. For a nonunit target $cp^h$ with $0<h<E$ and $p\nmid c$, keep $b=p^h$ and choose the upper blocks so $n\equiv p^h\pmod{p^E}$ and $B(n)\equiv c(4p^h-2)\pmod{p^{E-h}}$. Then $(4n-2)B(n-1)=nB(n)$ gives the target at $n-1$, since $4n-2$ is a unit. Arbitrarily many carries give zero. These observations concern the proof step, without disputing Theorem 1.1.

### Why well-separated blocks multiply

There is a short deduction from [Mellit and Vlasenko, Proposition 1(ii), p. 4](https://arxiv.org/pdf/1306.5811#page=4). Put $\Lambda(z)=z^{-1}(1+z)^2$, whose $n$th power has constant term $B(n)$. For $p^{d+E}\mid X$ and $0\le x<p^{d+1}$, successive applications of their congruence give

$$
\Lambda(z)^X\equiv\Lambda(z^{p^{d+1}})^{X/p^{d+1}}\pmod{p^E}.
$$

The exponents in $\Lambda(z)^x$ lie in $[-x,x]$. Only the two constant terms can contribute to degree zero after the substitution. Hence $B(X+x)\equiv B(X)B(x)\pmod{p^E}$, even with carries inside a block. The [Lean proof](../Extension/StructuralBlocks.lean) uses binomial identities. The separation rule itself follows from earlier machinery.

### What fixing the weight adds

Suppose $x$ is a word with highest one at position $d$. For $1\le j<E$ and $g\ge j$, put $U=B(p^E)$. The no-carry window identity of Berend and Harmse, Theorem 2.2, removes the first $d$ digits from the ratio below. Each discarded window sees identical digits in the two words. The elementary adjoining-one ratio and stabilization then give

$$
\frac{B(x+p^{d+g})}{B(x)}
\equiv \frac{B(1+p^g)}{B(1)}
\equiv U(1+\mathbf{1}_{g=j}p^j)\pmod{p^{j+1}}.
$$

All denominators are units. This is a second derivation of the [one-gap calculation](../Extension/Interaction.lean). The quantitative step is to reserve a factor $U$ for each remaining one. Among $p-1$ new gaps, use $c$ of length $j$ and the rest of length $E$. The normalized product changes by $1+cp^j$ modulo $p^{j+1}$. A unique $0\le c<p$ selects the next digit. Starting at the cube saves $(p-1)/2$ gaps and yields the [improved sufficient bound](../Extension/Improved.lean)

$$
t=s-1\ge \frac{3(p-1)}2+(E-3)(p-1),\qquad E\ge3.
$$

A strict inequality leaves a gap free to grow. Sharpness above the cube remains unresolved here. Taking $E=kr$ with $k,r\ge1$ and choosing an appropriate weight produces arbitrarily large composites passing the entire local test at $p$. Other prime divisors of the cofactor can still obstruct $C_r$.

## 4. Related results with different quantifiers

* **One diagonal.** [Moshe, Theorem 1 and Corollaries 2–3, pp. 250–251](https://www.impan.pl/shop/en/publication/transaction/download/product/83609#page=2), treats occurrence among $\binom{Cn}{Dn}$ modulo a prime. [He and Yuan, Lemma 3.1 and Proposition 3.3, pp. 437–438](https://ssmr.ro/bulletin/pdf/67-4/articol_4.pdf#page=9), use concatenation for attainable residue sets. Concatenation adds the weights of the inputs, so closure over all weights need not give closure at a single weight.
* **A row or a region of Pascal’s triangle.** [Garfield and Wilf, main theorem](https://fpsac-archive.github.io/FPSAC91/ARTICLES/Garfield_proc.pdf#page=1), and [Rowland, Theorem 2](https://arxiv.org/pdf/1001.1783#page=9), use digit frequencies or subword counts for row statistics. [Barat and Grabner, Theorems 6–7](https://www.math.tugraz.at/~grabner/Publications/Binomial.pdf#page=18), study distributions over pairs of indices. Such averages leave open occurrence on a sparse subset of the central diagonal.
* **Finite automata.** [Rowland and Yassawi, Theorems 1.2, 2.1 and 5.3](https://www.numdam.org/article/JTNB_2015__27_1_245_0.pdf#page=4), apply to the diagonal of $1/(1-X-Y)$, namely $B(n)$. See also [Straub, Theorem 2.4](https://arminstraub.com/downloads/pub/congruenceschemes-ct.pdf#page=7), on constant-term schemes. Intersecting the automaton for a specified residue with the language of canonical strings having exactly $s$ ones and $k$ trailing zeros already decides occurrence. A reachable cycle on a path to acceptance decides infinitude. This explains why a finite decision procedure alone would have a strong precedent.
* **Reflection at a midpoint.** [Mao and Sun, proof of Theorem 1.1(ii), pp. 6–7](https://arxiv.org/pdf/1601.04782#page=7), use $\binom{h}{u}\equiv B(u)/(-4)^u\pmod p$ for $h=(p^b-1)/2$ and $0\le u\le h$. By symmetry and $4^h\equiv1\pmod p$, this gives $16^u B(h-u)\equiv(-1)^hB(u)\pmod p$. The [endpoint obstruction](../Extension/StructuralEndpoint.lean) applies that reflection to $C_r$ by requiring $B(h-u)\equiv2\pmod p$. The reflection has a direct antecedent.

## 5. Limits of the comparison

The review combined the reference lists of the cited papers with public journal, arXiv, OpenAlex, DataCite and proof-repository searches. Queries included the cofactor bounds, the mixed examples, both “central” and “middle” binomial coefficients, fixed digit sums and weights, runs, restricted digits, prime-power windows, prescribed residues and $p$-adic density. Citation chains for Berend and Harmse, Garfield and Wilf, and Barat and Grabner helped identify results that do not mention Wolstenholme in their titles.

The original Davis and Webb paper was checked through its bibliographic record and later statements of the prime-power theory. The review of [Yaqubi and Mirzavaziri, §4, pp. 123–128](https://doi.org/10.22108/msci.2025.141789.1669), covered the English material and numbered formulas in the Persian text, without a complete translation. Historical computations are identified as reports by their authors. Citation indexes, subscription literature, non-English texts, code search and unpublished work have incomplete coverage.

Within that scope, the review found no earlier statement combining the extended first-power cofactor classification with unrestricted exponents, or giving the two sharp cubic thresholds under the simultaneous alphabet, weight and shift constraints. The elementary recurrences and several supporting criteria have explicit precedents above. Independent assessment of priority remains open.
