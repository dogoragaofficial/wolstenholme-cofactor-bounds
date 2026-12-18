# Independent review of cofactor 141 and the small-prime interval

## Provenance

Hughes's [result page](https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers) and the [edition 6 preprint](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-paper.pdf) state Theorem 1 for 2 ≤ m ≤ 140. Section 7, item (2), page 9 explicitly leaves m ≥ 141 outside the classification. The [verification dossier](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-verification-dossier.pdf) has occurrences of the digit string 141 inside other numbers, with no row for cofactor 141. The [blueprint](https://mathdiscoveries.org/blueprints/wolstenholme-converse-prime-powers) provides no separate 141 argument.

The local reference checkout is `c12885bb3a15a79cc8cd978071dbd9ab3bdbd083`. In `SmallPrimeFamilies.lean`, lines 142 and 145, the endpoints `List.range 141` and `m < 141` exclude 141. No separate supplied proof was available for line-by-line comparison. The following is an independent reconstruction using Hughes's verified reductions. It does not use the bounded empirical search or assume the list of Wolstenholme primes below any bound.

## Exact case analysis for 141

Write w(n) = binom(2n−1,n−1) and C₁(n) for w(n) ≡ 1 modulo n. Let n = 141 pᵏ, p prime and k ≥ 1.

* At p = 2, the odd part is 141 > 1. Hughes's parity lemma gives 2 ∣ w(n), which contradicts C₁(n).
* For odd p, C₁(n) implies p^min(k,e) ∣ w(141)−1, where e = 2 for p = 3 and e = 3 otherwise. This follows by reducing the congruence modulo p^min(k,e) and using the mod 9 or mod p³ iteration. It also works when p divides 141.
* Directly computing binom(281,140)−1 gives the following exact, squarefree product.

```text
184441768125917143587140263778690067344292712809110894158731083354874951636228668039
= 641 · 130927 · 915900409 · 10891209493 · 12581038747
  · 17511815216449084992069483586440260783550302743
```

All six primes exceed 282. This excludes all 31 eligible primes 5 ≤ p < 141 and every prime from 141 to 282. The same divisibility test excludes 3 and 47. Those two are excluded by the p-free cofactor convention anyway. For each of the six primes, k ≥ 2 is impossible by squarefreeness. When k = 1, each 141p except the one with p = 641 is 6 modulo 9. The base-three digit in position 1 is 2. At p = 641, 141p is 66 modulo 81, so the digit in position 3 is 2. Positions count from zero. Thus adding 141p to itself in base three produces a carry. Equivalently, 3 divides the central binomial coefficient, hence w(141p). This contradicts C₁ because 3 divides 141p. The Lean proof checks the same obstruction by Lucas's theorem directly on binom(282p−1,141p−1).

The list of eleven complete N−1 certificates in `Small141.lean` supports the four large factors and their recursive prime divisors. Smaller leaves, including 641 and 130927, use trial division. For each certified N, the base a has a^(N−1) ≡ 1 (mod N) and gcd(a^((N−1)/q)−1,N) = 1 for every prime q dividing N−1. Thus modulo any prime divisor of N its multiplicative order is N−1, which forces the divisor to be at least N. The script below independently checks the identities by integer arithmetic. Any Cᵣ with r ≥ 1 implies C₁, so the exclusion extends to all such r.

## Small-prime coverage

For 141 ≤ m ≤ 250 the finite table checks 3 ≤ p < m, skips p ∣ m and nonprimes, and rejects p^e ∣ w(m)−1. For each k = 1, 2 with pᵏ ∣ w(m)−1, a prime q ∣ m witnesses w(mpᵏ) ≢ 1 modulo q. The bound on k is a consequence of the divisibility test. It is not a cutoff on the theorem. The p = 2 branch uses parity for odd m.

| Cofactors | Eligible pairs with p ≥ 5 | First powers needing a witness | Squares needing a witness | Eligible p = 3 | First powers needing a witness at 3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 141–220 | 3026 | 35 | 1 | 53 | 0 |
| 141–250 | 4454 | 45 | 1 | 73 | 1 |

The only square candidate is (m,p) = (169,7). Here w(169) mod 343 = 148, w(1183) mod 1183 = 533 and w(8281) mod 8281 = 1716. The only candidate at three is m = 247, with w(247) mod 9 = 7 and w(741) mod 741 = 253. No eligible cell fails the test.

## Limits of extrapolation

The following first-occurrence claims concern the independent scan from 141 through 1093. The formal range proof only needs the rows through 250.

* The simple cubic obstruction first fails at (701,7), then at (737,7). These are not solutions. For k = 1, 2, 3 the three residues modulo 701 for m = 701 are 314, 409, 647. For m = 737 the residues modulo 11 are 0, 6, 0. For k ≥ 4, stabilization modulo 7⁶ gives w(mpᵏ) ≡ w(7m) modulo 7⁴. The latter residues are 1373 and 1030 respectively.
* The mod 9 test first fails at (1093,3). For k = 1, 2, 3 the residues modulo 1093 are 10, 264, 275. For k ≥ 4, stabilization modulo 243 gives w(1093·3ᵏ) ≡ 28 modulo 81.
* The small-prime branch itself cannot hold without an upper bound. Reversing the familiar pair gives 937·29 = 27173. A second example is 2543·787 = 2001341. Both pass C₁ by two Lucas evaluations and coprimality. These are known examples listed on page 1 of the preprint.

## Lean modules and public interfaces

The names below are in `WolstenholmeConversePrimePowers.Extension`. The implicit arguments m, p, k and t are natural numbers.

```lean
smallPrime (hlo : 141 ≤ m) (hhi : m ≤ 250)
    (hp : p.Prime) (hpm : p < m) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1
smallFive (hlo : 141 ≤ m) (hhi : m ≤ 250)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p < m) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1
smallThree (hlo : 141 ≤ m) (hhi : m ≤ 250) (h3 : ¬ 3 ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * 3 ^ k) 1
smallWitness_sound (ht : smallWitness m t = true) : ¬ PassesC (m * t) 1
cofactor141_all (hp : p.Prime) (hk : 1 ≤ k) : ¬ PassesC (141 * p ^ k) 1
```

The first four are in `Extension.Small`. The last is in `Extension.Small141`. Its statement deliberately permits p ∣ 141. The checks and counterexamples in `Extension.SmallAudit` are separate from the proof of the interval.

## Replay

Run `python -B tools/row141.py` without optimization to check the individual factorization, eleven certificates, direct binomials and the small-prime scan through 1093. The last scan is computational evidence. The uniform small-prime theorem in Lean ends at 250, with separate proofs of the exceptional pairs.
