# Which cubic residues occur at fixed digit weight?

This appendix derives exact counts, including the sizes of finite sets of representatives. The Lean files prove both sharp coverage thresholds, the interval description and the lifting bound. Exact multiplicities are supplementary deductions on paper. The final treatment of base 3 and the improved digit budget are in §8 of the [paper](../paper/Cofactors.pdf). The statement concerns one prime at a time. It does not assert that a simultaneous congruence at all prime divisors holds.

Let $p\ge5$ be prime, $s\ge1$, $t=s-1$, and
$$m=\sum_{i=0}^t p^{x_i},\qquad 0=x_0<x_1<\cdots<x_t.$$
Thus $p\nmid m$. Throughout, multiplicity counts distinct such $m$, with the shift $k\ge0$ fixed. Write $w(n)=\binom{2n-1}{n-1}$. A lift means one of the $p^2$ residues modulo $p^3$ reducing to $2^t$ modulo $p$.

**Theorem.** Every lift occurs as $w(mp^k)$ if and only if $s\ge (3p-1)/2$. Every lift occurs for infinitely many cofactors if and only if $s\ge (3p+1)/2$. At the first threshold precisely one lift has finite multiplicity, equal to $(p+1)/2$. One weight below that threshold precisely two lifts are missing.

## 1. The digit formula

Let $A$ and $B$ count pairs $i<j$ with $x_j-x_i=1$ and $2$ respectively. Then
$$w(mp^k)\equiv F_t(A,B):=
2^t\left[1+pA+p^2\left(B-A+\binom{A}{2}\right)\right]\pmod{p^3}.$$

To see this, put $D(u)=\binom{2u}u$, so $D(0)=1$. Cubic stabilization gives $D(pu)\equiv D(u)\pmod{p^3}$ for $u\ge1$, and equality holds at zero. See [Hughes, Lemma 24](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-paper.pdf). Exact cancellation gives
$$D(pu+1)=2D(pu)\frac{1+2pu}{1+pu}.$$
When the next two digits are $d,e\in\{0,1\}$, so $u\equiv d+pe\pmod{p^2}$, the ratio is $1+pd+p^2(e-d)$ modulo $p^3$. Strip the digits from low to high, padding the high end by zeros. The $s$ ones each contribute a factor of $2$. The sums of $d$ and $e$ over those positions are $A$ and $B$. The quadratic cross terms contribute $\binom{A}{2}$, including overlapping pairs. Cancel $2$ to obtain $w$. The initial $k$ zeros make no change.

## 2. Exactly which pairs occur?

Write $g_i=x_i-x_{i-1}$ for $1\le i\le t$. A **free gap** means $g_i\ge3$. Changing it to any integer at least 3 preserves both counts. Conversely, when every gap is 1 or 2 there are at most $2^t$ words. A pair occurs infinitely often exactly when some realization has a free gap.

For $0\le a\le t$, define
$$
(L_a,U_a)=
\begin{cases}
(0,t)&a=0,\\
(\max(0,2a-t-1),t-1)&a>0.
\end{cases}
$$
The possible $B$ at $A=a$ are **all** integers in $[L_a,U_a]$. Those admitting a free gap are exactly $[L_a,U_a-1]$. An interval with upper endpoint below its lower endpoint is empty.

Indeed $a$ counts unit gaps. For $a=0$, $B$ counts gaps equal to 2, which proves both statements immediately. For $a>0$, let $u$ count maximal runs of unit gaps, and let $c$ count gaps equal to 2. The distance-two pairs come from a single 2 or two successive unit gaps, so
$$B=a-u+c,\qquad
1\le u\le\min(a,t-a+1),\qquad 0\le c\le t-a.$$
A free gap requires $c\le t-a-1$. These bounds give the stated endpoints. Conversely, given $b$ in the ordinary interval, set $u=\max(1,a-b)$ and $c=b-a+u$. The endpoints imply the displayed bounds, with $c<t-a$ whenever $b<U_a$. Form one run of length $a-u+1$ and $u-1$ singleton runs. Separate the runs by nonunit gaps and append the remaining nonunit gaps. Assign $c$ of the nonunit gaps the value 2 and the rest 3. This constructs the required word.

At $a=t>0$, every gap is a unit, $B=t-1$ and no gap is free. At $t=0$ the sole word is $m=1$. At any $a>0$ the upper endpoint forces $u=1$ and $c=t-a$, so precisely $t-a+1$ words realize it, by placing the single run among the twos. At $a=0$ the upper endpoint has just one word.

## 3. Exact residue counts and finite multiplicities

It suffices to take $0\le a\le\min(t,p-1)$. Write $d_a=U_a-L_a+1$. The number of lifts attained, and the number attained infinitely often, are respectively
$$
N=\sum_a\min(p,d_a),\qquad
N_\infty=\sum_a\min(p,d_a-1).
$$
For each such $a$ with $d_a\le p$ there is exactly one finite lift, $F_t(a,U_a)$. Its multiplicity is 1 when $a=0$ and $t-a+1$ otherwise. This accounts for every finite lift.

**Proof.** Modulo $p^2$, the residue $2^t(1+pa)$ determines $a\bmod p$. At fixed $a$, incrementing $b$ by 1 increments $F_t$ by $2^t p^2$ modulo $p^3$, with period exactly $p$. The two intervals in §2 give both counts and the finite fibers at canonical $a$.

If a larger representative $A=a+jp$ with $j\ge1$ occurs, then $t\ge a+p$. When $a=0$ the canonical free interval already has size $t\ge p$. When $a>0$, $2a-t-1<0$ and its size is $t-1\ge p$. Thus every lift in that class already has infinitely many canonical representatives. In particular $A=t\ge p$ has no free gap itself, but its residue admits a different pair with a free gap.

## 4. Sharp thresholds

To cover every lift we must have $t\ge p-1$. The interval sizes are nonincreasing with $a$. The smallest size, at $a=p-1$, is
$$d_{p-1}=s-1-\max(0,2p-2-s)=\min(s-1,2s-2p+1).$$
For ordinary coverage require $d_{p-1}\ge p$, for infinite coverage $d_{p-1}\ge p+1$. Solving gives the claimed thresholds since $p\ge5$ is odd.

At $s_*=(3p-1)/2$, $d_{p-1}=p$ while $d_{p-2}\ge p+1$. The single exceptional lift $F_t(p-1,t-1)$ has multiplicity $t-(p-1)+1=(p+1)/2$. At $s_*-1$, $d_{p-1}=p-2$ while $d_{p-2}\ge p$, proving the two missing lifts claim. In particular the sufficient bound $s\ge2p-2$ for infinite coverage is sharp only at $p=5$.

**Application.** For every $p\ge5$ take $s=2p-1$. Then $2^t\equiv1\bmod p$ by Fermat and $s\ge(3p+1)/2$. For every fixed $k\ge1$ infinitely many odd composites $mp^k$ of this weight pass the local test modulo $p^3$. The theorem also gives infinitely many for each prescribed lift $1+hp+ip^2$. No conclusion about higher precision or other prime divisors follows.

## 5. Reproducible checks and failed strengthenings

Run `python -B -I -O tools/spectrum.py` in the verification repository. The checks use exact integers, with a second method for $w$ based on factorials stripped of powers of $p$ in `tools/baseline.py`. They do not prove the all-prime statements.

* Direct enumeration of 29,524 gap words over $\{1,2,3\}$ through nine gaps agrees with a separate recurrence. The recurrence counts every reduced gap word through 46 gaps and tests the formulas for 329 combinations of prime and weight, with $p=5,7,11,13,17,19,23$ and $1\le s\le47$.
* Independent factorial arithmetic checked 1,280 words of at most nine positions over five primes. At $p=5,7$ a further 222 evaluations check every lift at first coverage and two witnesses per lift at first infinite coverage, including a changed gap and a shift.
* The exceptional residue is $44\bmod125$ at $(p,s)=(5,7)$ with exactly three cofactors, and $211\bmod343$ at $(7,10)$ with exactly four. Thus ordinary coverage does not give infinite coverage at its endpoint.

| $p$ | $s$ | Lifts attained | Lifts attained infinitely often |
|---:|---:|---:|---:|
| 5 | 6 | 23 | 19 |
| 5 | 7 | 25 | 24 |
| 5 | 8 | 25 | 25 |
| 7 | 9 | 47 | 45 |
| 7 | 10 | 49 | 48 |
| 7 | 11 | 49 | 49 |
| 7 | 12 | 49 | 49 |

Examples in the tests also rule out dropping overlapping pairs, extending the unchanged digit formula to $p=3$ or modulo $p^4$, and interpreting local survivors as global solutions.


## 6. Prescribing all digits at any precision

The following construction gives a sufficient bound at every precision. The exact cubic thresholds above improve it at $E=3$.

**Theorem.** Fix an odd prime $p$, an integer $k\ge0$, precision $E\ge1$ and weight $s=t+1$. If $t\ge(E-1)(p-1)$, every residue $y\equiv2^t\bmod p$ is attained modulo $p^E$ by $w(mp^k)$ on the words defined above. If $t>(E-1)(p-1)$, each such residue is attained infinitely often.

**A weak stabilization identity.** For $a\ge1$ and positive $v$,
$$D(vp^a)=D(vp^{a-1})\prod_{\substack{1\le i\le vp^a\\p\nmid i}}\left(1+\frac{vp^a}{i}\right)
\equiv D(vp^{a-1})\pmod{p^a}.$$
This follows by extracting the factors with $p\mid i$ in the full product. In particular $U=D(p^E)$ is $2\bmod p$, and $D(p^h)\equiv U\bmod p^{j+1}$ whenever $h,E\ge j$.

**One high digit.** Let $x$ be a nonempty word with highest digit at position $d$, allowing trailing zeros, and put $N=p^{d+g}$, $g\ge1$. Since digits are at most 1, $p^d\le x<\tfrac32p^d$, including $p=3$. We have
$$D(x+N)\binom{x+N}{x}^2=D(x)D(N)\binom{2x+2N}{2x}.$$
In the product for $\binom{x+N}x$, all $1+N/i$ reduce to 1 modulo $p^{g+1}$ except at $i=p^d$. In the product for $\binom{2x+2N}{2x}$ the only exceptions are $i=p^d,2p^d$. This uses the strict upper bound on $2x$ and $p$ odd. Their ratio after squaring the first product in the denominator is
$$
\frac{(1+2p^g)(1+p^g)}{(1+p^g)^2}\equiv1+p^g\pmod{p^{g+1}}.
$$
All divisions here are by units. Consequently, for $1\le j<E$, any appended gap $g\ge j$ gives
$$
D(x+N)\equiv D(x)U\left(1+\mathbf{1}_{g=j}p^j\right)\pmod{p^{j+1}}.
$$
A gap $g\ge E$ gives simply $D(x+N)\equiv D(x)U\bmod p^E$. In particular appending a digit multiplies the residue by 2 modulo $p$.

**Construction.** Start at $x=p^k$. For a prefix with $q$ of its $t$ gaps still unchosen, track $Z=w(x)U^q$. Initially $Z\equiv2^t\equiv y\bmod p$. At stage $j=1,\ldots,E-1$ choose $p-1$ further gaps. Use $c$ gaps of length $j$ and $p-1-c$ gaps of length $E$, in that order. The new $Z$ is the old $Z$ times $1+cp^j$ modulo $p^{j+1}$, since $2j\ge j+1$. When $Z\equiv y\bmod p^j$, exactly one $c\in\{0,\ldots,p-1\}$ works at the next precision, because $Z$ is a unit. After the last stage, take all remaining gaps at least $E$. This preserves the final residue and allows infinitely many choices if a gap remains. The construction also covers $E=1$, when there are no stages.

For $E=2$ these thresholds are sharp. Modulo $p^2$ the formula from the one-high-digit computation is
$$w(mp^k)\equiv w(p^k)U^t(1+pA)\pmod{p^2}.$$
There are only $t+1$ possible values of $A$, and at most $t$ with a free gap of length at least 2. Thus $t=p-1$ suffices for coverage, but still leaves the all-unit word alone in its residue class. At $E=1$, $t=0$ gives the unique word $m=1$ and $t\ge1$ gives infinitely many.

**Full local survivors.** Fix $r,k\ge1$, set $E=rk$ and take $t=E(p-1)$. Then $2^t\equiv1\bmod p$ by Fermat and there is a spare gap. Infinitely many odd composites with $v_p(n)=k$ at this same weight satisfy $w(n)\equiv1\bmod p^{rk}$. Taking $E=rk+1$ and $y=1+p^{rk}$ instead gives infinitely many with $v_p(w(n)-1)=rk$. The other prime divisors still require independent tests.

**An exact finite procedure for arbitrary precision.** For a cut after a lower word $x$ of height $d$, replace $N$ in the same product calculation by $vp^{d+g}$, where $v$ is the entire upper word. When $g\ge E$, the two binomial factors are 1 modulo $p^E$, and stabilization gives $D(N)\equiv D(vp^E)\bmod p^E$. Thus changing that gap to any other length at least $E$ has no effect, even when further digits follow. Enumerating all $E^t$ gap words in $\{1,\ldots,E\}^t$ therefore gives the exact support. A residue occurs infinitely often precisely when a representative contains $E$. Otherwise its multiplicity is the number of its representatives in this finite enumeration.

**Evidence.** The same script exhausts the stage choices at $p=3,5,7,11$ through precisions $6,4,3,3$ respectively, with $k=0,1,3$. Independently evaluated factorial unit parts verify every lift among 2,130 terminal words across these 48 cases. Two different final free gaps are also tested for each word.

A further 3,822 comparisons on short words at $p=3,5,7$ through precision 4 check the truncation of internal gaps. At each tested $E>1$, changing a single gap from $E-1$ to $E$ in a two-one word changes the answer modulo $p^E$. Enumeration at precision 2 also verifies both endpoints at these primes.
