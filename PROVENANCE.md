# Provenance and review boundary

**Source of the question.** Mathias Lin requested a cofactor extension and structural analysis. AI systems developed and tested arguments, wrote the software, prepared the manuscript and carried out internal checks. The draft is supplied for review. The name of this project is not an attestation of independent human authorship, refereeing or priority. There is no affiliation with the original project.

## Original material

- [Tyler B. Hughes, result page](https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers) and [edition 6, 13 December 2026](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-paper.pdf), nine pages. Checked the entire paper, including the empirical section, formalization boundary and open directions in §7. PDF SHA-256 `f2310508ac7a21fd665f6580c123ebbad05e297856dcda60ca4e1e59770155c9`. The user-provided tracking URL resolves to the same work.
- [Git repository at the pinned revision](https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers/tree/c12885bb3a15a79cc8cd978071dbd9ab3bdbd083). The original was cloned separately. This package includes 13 unmodified Lean modules from its namesake directory, plus its toolchain and Lake dependency pins. Only line endings are normalized. The source credit and Apache 2.0 license are preserved.
- [Verification dossier](https://mathdiscoveries.org/static/papers/wolstenholme-converse-prime-powers/2026-12-13-v6/wolstenholme-converse-prime-powers-2026-12-13-v6-verification-dossier.pdf), SHA-256 `a214b88e33ca54df5e65772e485deff888f11909c1adbdaf71f4fa3ea4334bb3`. The current paper and the older archival PDF are distinct editions. See [the comparison notes](docs/numerics.md).

## Repository map and selection

1. `Defs` defines the coefficient, congruence and prime condition. `Basic`, `Jacobsthal`, `PrimePowers` and `Families` supply parity, product congruences, prime-power propagation and necessary divisibility conditions. `Witnesses` proves finite examples and exceptions.
2. `Kernel` gives the fast coefficient and digit routines with correctness proofs. `SmallPrimeFamilies` covers the original small-prime interval. `Pocklington` checks primality. `T2Data` and `T2Cert` give the large-prime table and its correctness. `Prefilter` proves the mathematical sieve implication. `PrimeCert` checks the smaller exceptional prime.
3. [Extension/Hughes.lean](Extension/Hughes.lean) is a marked extraction from the original `External.lean`. It retains the proofs of monotonicity and the cofactor results. It omits the separate prime search hypothesis, conditional corollary and the corresponding large constant calculation. [tools/hughes.py](tools/hughes.py) checks this extraction directly against the original Git blobs.
4. The upstream challenge template, solution and comparison wrappers, testing examples, generated receipts and the large prime-certificate module are outside this proof closure. The independent Python checks compute both exceptional residues to the fifth power. This project does not claim to have rebuilt the entire upstream registry submission, including unrelated targets.
5. The computational section in the manuscript is distinct from the original theorem. The original source of both exhaustive programs was not available at the checked links. The independent program here derives its search from the least-prime partition and takes no list of mixed solutions as input. The original first pipeline is not used.

## Recheck the upstream comparison

From the root of this verification project, with Git and Python 3.11 or later installed, run the commands below. The checker reads the specified commit using Git, independently of the working copy's line endings.

```sh
git clone https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers.git ../hughes
python -B tools/hughes.py ../hughes
```

## Discovery inputs

[discovery](discovery) contains arithmetic hints from local calculations and read-only FactorDB lookups. The [factor notes](discovery/README.md) identify missing inputs, rejected searches and the roles of the different programs. Neither probable primality, the database nor any factorization software has authority in the proofs. No private accounts, binary factorization programs, machine-specific build caches or unpublished correspondence are included.

The [literature appendix](docs/previous-work.md) gives the scope of the search and directly relevant overlaps. No theorem of this draft depends on a claim that the corresponding observation is new.
