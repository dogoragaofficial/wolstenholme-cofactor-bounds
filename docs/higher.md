# Weights above the cube

The main theorem for precision $E\ge3$ supplies a sufficient weight. The [finite experiment](../tools/higher.py) explores sharpness. Its support counts are **computational evidence**. The [two-cofactor counterexample](../Collision.lean) is checked separately in Lean. There is no conjecture here that a universal threshold is independent of the shift.

## A concrete obstruction

For a fixed odd prime $p$, consider $m$ whose only nonzero digits are ones, including the units digit. Put $w(m)=\binom{2m-1}{m-1}$. In base 3 take

$$a=1+3+3^5=247,\qquad b=1+3^5+3^6=973.$$

Both have weight three, one adjacent pair and no pair at distance two. Direct integer computation gives

$$w(a)\equiv w(b)\equiv52\pmod{243},\qquad w(3a)\equiv115,\quad w(3b)\equiv34\pmod{243}.$$

Thus no function of the old residue alone gives the shifted one for all these words, even with both pair counts and the weight fixed. At the cube the shift is just a translation at 3 and the identity above 3. This example invalidates carrying that rule unchanged to higher precision. It says nothing about either integer being a global solution.

## How to reproduce the finite search

Run `python -B tools/higher.py` and compare against [higher.csv](../evidence/higher.csv). A weight $s$ specifies $s-1$ positive gaps. Start at $x=p^k$ and successively add higher ones. Cap each gap at $E$ by the block separation of §7 of the paper. A capped gap equal to $E$ can be stretched indefinitely. Conversely, if no word for a residue contains such a gap, every representative has bounded length.

The program stores a set of residues for each of the following states.

1. The highest occupied exponent, capped at $E-1$.
2. The $E-1$ highest positions at or below that exponent, as a mask recording whether each is occupied. Bit zero denotes the top one.
3. Whether a gap of length at least $E$ has already occurred.

To add a top one at position $L$, set $a=\min(L,E-1)$ and $b=\lfloor x/p^{L-a}\rfloor$. The mask and the gap determine $b$ even after the absolute height is forgotten. The update multiplies the old residue by

$$B(p^a+b)/B(b)\pmod{p^E},\qquad B(x)=\binom{2x}{x}.$$

For $L<E-1$ this is the defining ratio. For larger $L$, in the product for $\binom{p^L+x}{x}$ every index not divisible by $p^{L-E+1}$ contributes a factor congruent to 1 modulo $p^E$ after cancelling powers of $p$. The other indices give $\binom{p^a+b}{b}$. The doubled product works the same way, since the low digits of $x$ double without a carry. Finally $B(p^L)\equiv B(p^a)\pmod{p^E}$ by stabilization. The factorial identity in §6 gives the claimed ratio. All relevant central coefficients are units since the words have no carries.

The code uses a factorial unit evaluation for the ratios. For the first four gaps it compares every state and residue set with direct evaluation of the corresponding whole words. At $p=3,E=6,k=0,1$ this cross-check extends to all $6^5=7776$ gap tuples at weight six for each shift. Multiplication by a new isolated high digit at gap $E$ sends all lifts at a given weight injectively to the allowed lifts at the next weight, since the multiplier is a fixed unit congruent to 2 modulo $p$. This also creates an extensible gap. Thus after coverage the next weight always allows unbounded representatives. The data reveal where both properties can start at the same weight.

## Sample observations

Here “full” is the first weight with all allowed lifts and “free” is the first at which every lift has a representative with a gap at least $E$. The last column is the proven sufficient weight for ordinary coverage.

| $p$ | $E$ | $k$ | Full | Free | Sufficient |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 0 | 6 | 7 | 8 |
| 3 | 5 | 1 | 6 | 6 | 8 |
| 3 | 6 | 0 | 6 | 7 | 10 |
| 3 | 6 | 1 | 7 | 7 | 10 |
| 5 | 5 | 0 | 10 | 10 | 15 |
| 5 | 5 | 1 | 9 | 10 | 15 |
| 11 | 4 | 1 | 18 | 18 | 26 |
| 19 | 4 | 1 | 31 | 31 | 46 |

At precision six in base three, even the first weight of ordinary coverage changes with the shift. At precision five in base five the change goes in the opposite direction. These observations motivate asking for the role of the low boundary digits in a higher-precision formula. The finite code does not establish a general law for that dependence.
