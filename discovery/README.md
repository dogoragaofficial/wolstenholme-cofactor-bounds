# Arithmetic hints and unresolved inputs

This folder documents discovery. Only the exact tables in [data](../data) feed the certificate generator. The Lean kernel checks its own copies of the data. A probable-prime label cannot remove a row from the gap list.

## Deterministic reconstruction

From the repository root, run `python -B tools/derive.py` and `python -B tools/certificates.py` to compare the stored tables and generated proof files. Add `--write` to each in that order to regenerate in a scratch copy. Trial division handles leaves below $2^{20}$. For a larger parent choose a divisor of $N-1$ by considering the available prime powers in descending order of size. Take enough certified factors to reach $(F+1)^2>N$, then choose the first working common base from 2 through 499. Missing factors, incorrect products and reproducibility failures are reported. This selection is deterministic for the supplied ordered hints.

The maps `factors.json` and `pminus1.json` give factors with repetition of $D_m$ and $N-1$, respectively. Multiplying by the optional residue in `residuals.json` or `pminus1_residuals.json` completes each product. The checker recomputes every original binomial and verifies the outstanding residues fail the base-2 Fermat test. The gap list follows from product completeness and the availability of recursive proofs.

| Stage | Outcome |
|---|---|
| Odd cofactors 141–249 | 55 targets, 49 fully split by the discovery programs |
| Missing splits | 227, 231, 235, 237, 245, 249 |
| Missing recursive primality proof | 243, with a 118-digit unresolved part of a predecessor |
| Certified odd rows | 48, in two independently usable sets of 35 and 13 |
| Additional even cofactors 142–250 | All 55 excluded by parity |

For 243, a 141-digit factor was reported prime during discovery. It does not have a complete certificate here. The other candidate $p=2917$ is ruled out individually. The exact small-prime theorem and all partial rows have separate scopes.

## Discovery history

Local splitting used FLINT, GMP arithmetic and [YAFU 3.1.9](https://github.com/bbuhrow/yafu/releases/tag/v3.1.9) on Windows x64. YAFU's executable SHA-256 was `02427d7915781a3412f9531276efe46d9f36e2fff966d1e90b9e051202458b7a`. Search stages included trial division, rho, $p-1$, $p+1$, ECM and quadratic sieving. A mirror returned HTML instead of a binary and that response was discarded. No binary is included or required for proof verification.

The two `discovery.json` files record local attempts, arguments, seeds, splits, elapsed times and interrupted searches. Timings and relation collection can vary. At 159 a run stopped after independently verifying an available split. A predecessor sieve at 183 was changed to a multi-thread run. At 211 a time-limited sieve resumed. At 213 a redundant pretest was abandoned. At 215 the difficult step was the predecessor of a 125-digit prime. The successful split came after resuming work on a 99-digit composite. None of the unsuccessful searches is evidence of primality.

Read-only [FactorDB](https://factordb.com/api) lookups supplied arithmetic hints, including splits for 159, 177, 197, 199, 201, 203, 205, 207, 217, 219, 221, 223 and 225, with an independent match at 179. The later lookups covered all twelve odd cofactors from 227 to 249. The `public_*.json` files preserve expressions, responses and resource information. Public predecessor and incomplete-row lookups did not close the seven remaining gaps. Every used factor is verified separately. Rerunning heuristic discovery or querying any external database is unnecessary.
