# Research log

**18 December 2026 · Europe/Stockholm**  
This log records the questions, tests, changes of direction and proof status. It separates the facts reproduced from the literature, the extensions developed here and the remaining uncertainties. The project was directed by Mathias Lin and carried out with AI assistance. All reviews reported here were internal.

## 1. Scope and source control

The investigation began from [Hughes’s result page](https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers) and the [pinned Git revision](https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers/tree/c12885bb3a15a79cc8cd978071dbd9ab3bdbd083). The additional tracked URL specified the same page. The nine-page edition 6 paper, its verification dossier and the repository were compared. The original checkout was kept separate and clean. See [provenance](PROVENANCE.md) for hashes and the proof dependency map.

Three bounds could easily be confused.

1. The cofactor theorem bounds $m=n/p^{v_p(n)}$. It has **no cutoff** on $n$, $p$ or $v_p(n)$.
2. The conditional statement about pure prime powers bounds the prime base and uses an external search. Its cofactor is 1.
3. The empirical census ends at $2\cdot10^{13}$. Even a correct census cannot imply an all-exponent classification at a fixed cofactor.

The source's challenge template was unsuitable for proof checking. The release includes the relevant proof sources and an exact extraction of the cofactor lemmas from the external-results module. There is no hypothesis on a list of Wolstenholme primes in the extension.

## 2. Establishing the baseline

**Existing result, independently reproduced.** The factor table was parsed as literal data. Every product and all 647 certificates were checked using integer arithmetic, with smaller proven factors preceding larger ones. The full 139-row classification and the exception agreed. The two large-prime candidate pairs surviving the first digit at all primes were $(9,37)$ and $(29,937)$. The residue 7 modulo 9 for 333 eliminates the first. For 27,173 the residue 117 modulo 841 eliminates the second-power condition. See [baseline](docs/baseline.md).

Testing the first few powers at each prime without controlling the rest would leave a logical gap. The proof uses the precise prime-power drop from the product argument. In particular at 3 the first drop generally loses one digit. The calculation $B(3)=20\not\equiv 2\pmod{27}$ rules out treating 3 identically to the larger primes. The intermediate branch was rechecked without relying on the factor lists. All 62 first powers and the four relevant squares failed. Nine intentionally damaged copies of the original evidence were rejected.

## 3. Reconstructing 141

**Independent proof, not an audit of an unseen text.** The theorem ends before 141. The wording of §7, the repository interval bounds, the dossier and the project page did not supply a separate argument for this row. An exact reconstruction was therefore used, without attributing its specific steps to Hughes.

The binomial difference factors as six distinct primes, all above 282. The independent small certificate uses eleven complete predecessor factorizations. A repeated prime would have invalidated deletion of all $k\ge2$, so multiplicity was checked explicitly. The initial proposed shortcut that all six first powers fail for the same low base-3 digit is false. Five have remainder 6 modulo 9. The sixth, 641, needs a later carry, giving remainder 66 modulo 81. Direct Lucas evaluation gives zero at both 3 and 47 for all six. This proof includes the nonreduced choices of base 3 and 47. See [row analysis](docs/small.md) and [Lean proof](Extension/Small141.lean).

## 4. Extending 140 to 226 and testing through 250

**New bound in this project.** The first target was all 30 odd cofactors in 141–200. The work then expanded to 210, 220 and 250. Even rows are resolved by parity. For each odd row calculate $D_m=\binom{2m}{m}/2-1$. No probable-prime test or database label is used as a proof. Saved hints are sufficient to regenerate a smaller recursive certificate tree without rerunning factor searches. See [discovery notes](discovery/README.md).

- The first obstruction at 215 was an incomplete factorization of a predecessor. The prime itself looked plausible, but its label could not discharge a Lean primality goal. Final resolution came from splitting a 99-digit composite in the predecessor computation. All rows through 226 then closed.
- The two generated tables contain 406 and 165 certificate entries. Counts are by table, not a claim that the two dependency trees are disjoint. They cover 48 odd rows. All 193 factors above $2m$ occur to exponent one and have a rejecting witness. Of those, 185 give zero. A carry-only strategy misses eight nonzero mismatches, including $m=169,p=677$ at 13.
- In the added small-prime interval, 46 first powers and one square require witnesses. The latter is $m=169,p=7$. The first-power case at $p=3$ is $m=247$. All 110 rows pass this branch, even where an unrelated large-prime certificate is missing.
- The first unresolved cofactor is 227, with a 122-digit composite residual. Five further unsplit targets are 231, 235, 237, 245 and 249. For 243 the unresolved node is a predecessor, rather than a missing proposed split of $D_m$. For its candidate 2917, $w(708831)$ is 1 at both primes but 7 modulo 9 and 34 modulo 243. Lean proves the individual obstruction. That does not settle the other candidate.
- Negative tests remove a row, alter a factor power, corrupt a witness, substitute a composite divisor, duplicate a certificate, introduce zero multiplicity or change a key. Both extension tables reject all seven changes. Trial division, Lucas digits and unit factorials were also cross-checked independently.

**Counterexamples to extrapolation.** Beyond 250 the small-prime divisibility shortcut first fails at $(701,7)$ and $(737,7)$, then at $(1093,3)$ for the ternary precision. The scan up to 1093 is in [row141.py](tools/row141.py). Computing one further digit at $mp$, with separate tests for $k=1,2,3$, resolves all exponents of these three pairs in Lean. The reversed pair $937\cdot29$ really passes. The known second example $787\cdot2543$ shows that the single-exception theorem must change by cofactor 787 at the latest.

## 5. Infinite families and tests that failed

**Shift and separation.** The direct factorial identity first suggested imposing a no-carry condition on twice the low block. That restriction is unnecessary. A carry contributes exactly the factor needed to offset the one-digit loss in the doubled binomial. Reducing the gap by one does fail, already at $B(6)-2B(5)=420$. A second example with blocks 26 and 31 at 5 passes the square test and fails the cube. [Structural notes](docs/structural.md) give the argument, counterexamples and separate explorations at 3.

**Cubic formula.** Keeping only adjacent pairs fails on overlapping ones. The two endpoints of 111 contribute a distance-two pair as well. After adding that statistic the expansion is determined by the two counts for every $p\ge5$. At 3 it still fails, since $w(4)=35$ gives 8 modulo 27 in place of 17. The missing term comes from the scale formula for $B(3a)$ and is a translation at fixed weight and shift. The recurrence and scale formula have precedents in Helou and Terjanian. The unchanged cubic polynomial also fails one digit higher. At $p=5$ the actual $w(6)$ is 462, versus 587 modulo 625.

**Where exclusion succeeds.** Weight three, five and fifteen obstructions follow by requiring the target counts to be feasible. Five and fifteen really need the third local digit in the illustrated examples. Weight seven at $p=7$ survives the cubic test with cofactor 943993 but fails at 17. At 3 a cofactor 121 with five ones survives the cube but fails at 11. No global existence claim follows from these local passes.

**Finite versus unbounded occurrence.** Replacing a long gap by a longer one preserves the cubic residue. This does not imply that every realized residue has infinitely many representatives. At $p=5$ and weight 7 all 25 lifts occur, but 44 has only three representatives. At $p=3$ and weight 4 two classes have finite multiplicity. Distinguishing an extensible gap gives the one-unit difference between the two sharp thresholds. The combinatorial test includes 29,524 direct gap words. A separate 4,372 shifted ternary words checked the correction, finite classes and thresholds by factorial units.

**Higher precision.** The first construction used a generator congruent to $1+p$ modulo $p^2$ and an adjustable block count. Its weight is target-dependent. The next construction reserved $p-1$ slots per new digit and used the leading interaction with a new high one. Starting this construction from the exact cubic spectrum saves $(p-1)/2$ slots. The strengthened bound passed 7,131 terminal-word checks in 33 parameter sets. All-prime proofs of both bounds are in Lean. Optimality for $E\ge4$ is not asserted.

**Testing shift invariance.** The cubic formula suggests that a change in the initial shift might always act by a fixed function on the old residue. The ternary pair 247 and 973 disproves it modulo 243. Both yield 52, but their triples give 115 and 34. This [obstruction](Collision.lean) is separate from the [57 finite support experiments](docs/higher.md). At precision six and weight six, evaluating all 7,776 capped gap words at each of two shifts gave 243 versus 241 residues. In base five at precision five the change in first full weight goes in the opposite direction. An assumption of shift independence or a uniform direction of change would therefore have been unwarranted.

## 6. Literature and corrections

The [literature appendix](docs/previous-work.md) distinguishes results already implied by earlier theorems, partial overlaps, the formal extensions and remaining questions. Helou and Terjanian report factors through 149, Hussein settles substantial individual-prime regions, and the mod-9 ternary criterion has an explicit antecedent. Some first-power candidates already have another cofactor in Hughes's interval. These observations prevent counting every eliminated integer as new. Bibliographic databases and repositories have incomplete coverage.

The repeated-block step on p. 38 of Berend and Harmse was tested under its own order hypotheses. For $p=3$ and 5, two copies of 1 give 13 modulo 27 and 504 modulo 625 in place of 4. Accounting for the shifted upper block repairs this step, since the modified generator still agrees at the square. The proof and both examples were checked in Lean. The unrestricted distribution theorem is not contradicted.

Internal review caught an induction boundary in the written reflection proof. Higher parts of the low-digit split can be zero. The statement now includes $B(0)=1$ and the application restores the positive-cofactor hypothesis. The deficit-one conclusion keeps $p\ge7$, with 5 a counterexample to the unrestricted statement. The block proof now states explicitly how its weight is chosen.

**Attribution follow-up.** The standalone paper now gives the deduction from Mellit and Vlasenko's Proposition 1(ii) already described in the literature appendix. The polynomial argument establishes the block product even in the presence of carries. The accompanying Lean proof uses factorial identities. The [overlap replay](tools/overlap.py) extends the comparison through 250, including the case $p=3$ and the square hit. Among 47 small-prime triples, parity resolves 18 and 19 fall in the original range after changing the prime. The remaining ten admit carry witnesses. This is supplementary arithmetic on the table and does not change the Lean results.

## 7. Numerical replication and verification

**Separate evidence.** The original search code was not part of the checkout. The baseline directly checked the nine listed values, independently counted prime powers at both limits, and ran smaller exhaustive comparisons. A second implementation enumerates mixed integers by their least prime divisor using exact digit matching and factorization. It passed boundary tests, checks on disjoint work units and pilot runs. One Windows status-file replacement was interrupted. The driver validated all 1,936 saved work units before resuming the 3,192-unit computation. The progress log is not a proof of coverage.

For additional independence, a separate prime scan covered all 314,111 primes from 5 through 4,472,135. The interval calculation summed 56,305,847,108 exact terms in total. The only zeros above 7 were 16,843 and 2,124,679. Direct fifth-power products give fourth digits 3,323 and 1,624,374. This repeats only the base range needed for the finite census. See [the derivation and checks](docs/prime-scan.md).

**Formal verification.** Project sources were compiled serially against the pinned dependencies. Reducing exact large central binomials by expanding the factorial definition was too expensive. Replacing those evaluations with the proven fast recurrence and trial-division routines made the checks practical. The development audit reported only the three standard axioms or subsets for all 93 requested declarations. The portable replay creates new project objects, validates every report and rejects unexpected assumptions. Explicitly separating old objects, fresh builds and saved transcripts guards against treating cached results as a new proof check.

**Final checks.** The clean main build reproduced all 93 dependency reports exactly. A second fresh build proved the fifth-digit counterexample and its consequence. The runs cover 54 different local sources with 95 reports. The [recorded builds](evidence/build.txt) pin each source set. All 3,192 mixed-integer units completed. The archive passed reconstruction of the schedule, unit digests and independent digit counts. The [combined totals](evidence/census.txt) agree at $10^{12}$ and $2\cdot10^{13}$. No computation outside Lean is an assumption of the cofactor or digit theorems.

## 8. Questions left open

- Can partial information about divisors replace the remaining large factorizations? The current product certificate cannot discard a composite residual.
- Can a criterion impose simultaneous restrictions at two primes for arbitrary cofactor width? At one prime, exact local agreement at any fixed precision occurs infinitely often for suitable fixed weights.
- What is the least weight ensuring complete coverage at every higher weight for $E\ge4$? The current sufficient bound is constructive. No conjecture of equality is required.
- Do the sharp weight thresholds appear in earlier work under another formulation? The review found no match within its documented scope. Expert review remains necessary.
