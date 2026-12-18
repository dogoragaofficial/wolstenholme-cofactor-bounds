# Independent check of the prime bases needed for the search

The cofactor proof uses none of this computation. Hughes's separate statement about pure prime powers cites the much larger search of [Booker, Hathi, Mossinghoff and Trudgian, Theorem 1.1](https://arxiv.org/abs/2101.11157). To check the empirical results through $2\cdot 10^{13}$ on their own, it suffices to identify the Wolstenholme primes $5\le p\le\lfloor\sqrt{2\cdot10^{13}}\rfloor=4,472,135$. This section gives a direct check at that shorter cutoff. It does not repeat the search to $10^{11}$.

## Short interval

The interval $(p/6,p/4)$ is classical. See Stafford and Vandiver's congruence, [equation (2.2) in Booker et al.](https://arxiv.org/pdf/2101.11157#page=5). For convenience we derive the needed special case from products and permutations.

Let $p\ge11$ be prime. In congruences use unit denominators, and set $S=\sum_{i=1}^{p-1} i^{-2}$ and $H_d=\sum_{i=1}^{\lfloor p/d\rfloor} i^{-3}$. As in §1 of the paper, multiply the product for $w(p)$ by $\prod_{i=1}^{p-1}(p-i)/i=1$. Then

$$w(p)\equiv1-p^2 S\pmod{p^4}.$$

For $a=2,3$ the numbers $ai-p\lfloor ai/p\rfloor$ permute the nonzero residues. Expanding their inverse squares to first order yields

$$a(a^2-1)S\equiv 2p\sum_{i=1}^{p-1}\lfloor ai/p\rfloor i^{-3}\pmod{p^2}.$$

The upper half reflects to the negative lower half for cubes. At $a=3$ the middle third cancels in pairs. Thus $3S\equiv-pH_2$ and $6S\equiv-pH_3\pmod{p^2}$. In particular $S$ vanishes modulo $p$ and $H_3\equiv2H_2\pmod p$.

Split the indices in $H_2$ into even and odd. The evens contribute $H_4/8$ and replacing each odd $i$ by $p-2j$ contributes $-(H_2-H_4)/8$. Doing the same in $H_3$ gives $H_6/8-(H_2-H_3)/8$. Consequently $2H_4=9H_2$ and $H_6=7H_3+H_2=15H_2$ in the field. For $T=H_4-H_6$ this proves

$$63\,(w(p)-1)/p^3\equiv-2T\pmod p.$$

The quotient is an integer. A zero of $T$ is equivalent to $w(p)\equiv1\pmod{p^4}$ for these primes. Direct binomials handle 5 and 7. In particular dividing by 63 indiscriminately would make 7 a false hit.

## Finite calculation

The executable sieves the entire inclusive range. It records a row without a header for each prime from 11 onwards, giving $p,T\bmod p$. To add $1/i^3$ to $A/B$, update the pair to $(A i^3+B,B i^3)$ modulo $p$. Each denominator is a unit. One final modular exponentiation suffices. The last equality $BT=A$ is checked independently in the loop. The largest cube is below $2^{61}$ and all products of reduced residues plus one reduced residue are below $2^{45}$. Since $p$ is odd, $\lfloor(2^{64}-1)/p\rfloor=\lfloor2^{64}/p\rfloor$. Multiplication by this reciprocal and taking the high half gives a quotient short by at most one for every unsigned 64-bit input. One subtraction completes reduction.

From the repository root, with an x64 C++17 compiler and Python 3.11 or later, run the following.

~~~sh
c++ -std=c++17 -O3 tools/prime_scan.cpp -o prime_scan
python3 -B tools/prime_check.py --replay ./prime_scan
~~~

With MSVC use `cl /O2 /EHsc /std:c++17 tools\prime_scan.cpp` and pass the resulting executable. The portable check without the last two arguments validates only the saved table. It reconstructs the prime list in Python, compares the short formula with direct binomials through the fourth root of the search bound, and sums inverse cubes individually on a deterministic sample including every zero. The exact fifth-power residues of the two hits are checked separately in the baseline replay. These are computational checks outside Lean.
