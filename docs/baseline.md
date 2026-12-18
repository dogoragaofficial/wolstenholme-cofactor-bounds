# Independent replay of Hughes’s cofactor theorem

18 December 2026. This is a reproduction of existing results. The calculations do not assert priority or count as a separate review by a human mathematician.

## Material and method

- [Tyler B. Hughes, edition 6, 13 December 2026](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-paper.pdf), especially §§3–5. PDF SHA-256 `f2310508ac7a21fd665f6580c123ebbad05e297856dcda60ca4e1e59770155c9`.
- [Original factor data at commit c12885b](https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers/blob/c12885bb3a15a79cc8cd978071dbd9ab3bdbd083/WolstenholmeConversePrimePowers/T2Data.lean). SHA-256 after normalizing line endings to LF is `ec080fcc11e68ebec0644588ad234ca4c1314c4a4d88ebcfb6e305d3618e2289`.
- Run `python -B -O tools/baseline.py` from the repository root with Python 3.11 or later. No third-party modules, Lean installation, network, or precomputed Python results are used. The output is a JSON record. Any failed check stops the program with a nonzero exit code.

The script treats the supplied integer lists as witnesses. It checks every factor product against the central binomial coefficient computed by Python’s integer routine. It proves each large factor prime by increasing numerical order, so a certificate may use only proved smaller primes. For a candidate $N$, it verifies a completely factored divisor $F$ of $N-1$, $N<(F+1)^2$, a Fermat power residue of 1, and each required Pocklington gcd. For each prime divisor $r$ of $N$, the order of the base modulo $r$ is divisible by $F$ and divides $r-1$. Hence $r\ge F+1>\sqrt{N}$. For primes below $2^{20}$, direct trial division suffices.

The independent local calculation writes the factorial as a power of a prime times a unit. The unit product over one full prime-power period is the product of all self-inverse units, since the others pair with their inverses. This gives $-1$ for odd primes and $+1$ for powers of two from 8 on. Removing the multiples of $p$ reduces the argument to its quotient by $p$. At odd $p$ modulo $p^2$, blocks of length $p$ suffice because the inverses of $1,\ldots,p-1$ sum to zero modulo $p$. A first version reduced the three large semiprimes by Jacobsthal before testing the square modulus. The final version computes the residues at the original integers and checks the reduction separately.

## Reproduced Theorem 1 inputs

- 139 factorizations for every $2\leq m\leq140$ contain 508 prime-power terms. All 647 Pocklington certificates pass, with maximum chain depth seven and largest prime having 72 digits. Direct trial division covers 557 distinct small primes across the factor and certificate lists.
- The 384 pairs with $p>2m$ are squarefree at $p$. Parity excludes 206 pairs. Lucas excludes another 176 at an odd prime dividing $m$. The radical test leaves $(9,37)$ and $(29,937)$. Computing the full prime-power conditions on every cofactor leaves just $(29,937)$, since $w(333)\equiv7\pmod9$. Direct evaluation confirms that 27,173 passes $C_1$ and fails $C_2$.
- Trial division and direct binomial evaluations independent of the factor lists find 62 intermediate pairs with $5\le p<m$, $p\nmid m$ and $p\mid w(m)-1$. None reaches multiplicity three. The four square cases are $(104,17),(107,7),(113,7),(137,17)$. All 62 first powers and four second powers fail $C_1$. The largest integer in these direct tests is 39,593.
- The 46 odd cofactors coprime to 3 all fail at $k=1,2,3$ and obey $w(3m)\not\equiv 1\pmod{81}$, excluding higher exponents by Hughes’s Lemma 27. The even and $p=2$ cases follow from parity for integers with an odd factor greater than one.

## Checks outside the bounded cofactor table

The products modulo $p^5$ give $w(p)\equiv1+c p^4\pmod{p^5}$ with $c=3,323$ for 16,843 and $c=1,624,374$ for 2,124,679. Both nonzero digits and all four product residues agree with §§3.2 and 4.

For an independent small search the exact recurrence $n w(n)=(4n-2)w(n-1)$, starting with $w(1)=1$, runs through 100,000. It checks every composite against the odd Lucas prefilter. Of 97 prefilter survivors, 77 pass $C_1$ and none pass $C_2$ or $C_3$. The mixed survivors are 333, 27,173, 30,899 and 61,479. Only 27,173 passes $C_1$ among them.

For the two large cutoffs a sieve through 4,472,135 and enumeration of odd prime powers reproduce 80,032 and 317,613 odd composite prime powers. Of those, 79,724 and 317,086 pass $C_1$ respectively. This count uses the prime-power stabilization theorem, the separate behavior at 3 and exact $w(p)$ tests at all 317 primes from 5 through 2,114, the fourth-root cutoff for the larger search.

All nine mixed entries listed on page 6 pass the radical prefilter. Each row gives one explicit failure of the first condition that fails. The residue is $w(n)$ modulo the indicated divisor of $n$ or $n^2$.

| Integer | First failure | Modulus | Residue |
|---:|:---:|---:|---:|
|333|$C_1$|9|7|
|27,173|$C_2$|841|117|
|30,899|$C_1$|2,809|1,591|
|61,479|$C_1$|243|175|
|115,625|$C_1$|3,125|2,166|
|708,831|$C_1$|243|34|
|2,001,341|$C_2$|619,369|502,894|
|2,126,493|$C_1$|729|520|
|16,024,189,487|$C_2$|4,794,039,121|3,865,890,327|

No numerical discrepancy was found in the tested inputs. The nine mixed entries were taken from the paper for individual verification. This script does not prove that the list exhausts all mixed integers through $2\cdot10^{13}$ or that all Wolstenholme primes below $10^{11}$ have been found. Neither external search is needed for Theorem 1.

## Negative controls

Nine altered inputs were rejected, covering missing and duplicate proofs, a failed gcd, an insufficient factored divisor, a composite leaf, a self-reference, missing cofactor coverage, a zero multiplicity, and a wrong product. For an independent check of both residue routines the script compares with exact binomials at every $1\le n\le120$ for six small primes and four exponents, including powers of two.
