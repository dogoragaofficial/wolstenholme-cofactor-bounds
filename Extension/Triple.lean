module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.ModEq

/-!
The ternary central binomial congruence of Helou and Terjanian.
Separate the multiples of three before reducing modulo 27. The remaining
factorial product is a unit, so cancellation works even when the central
binomial coefficient itself is divisible by three.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension.Ones

open Nat

private def pair3 (i : ℕ) : ℕ := (3 * i + 1) * (3 * i + 2)

/-- The product of the integers in [1, 3a] that are prime to three. -/
private def stripped : ℕ → ℕ
  | 0 => 1
  | a + 1 => stripped a * pair3 a

private theorem stripped_coprime (a : ℕ) : Nat.Coprime 3 (stripped a) := by
  induction a with
  | zero => exact Nat.coprime_one_right _
  | succ a ih =>
    rw [stripped, pair3, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_left_add_right, Nat.coprime_mul_left_add_right]
    exact ⟨ih, by decide, by decide⟩

private theorem factorial_triple (a : ℕ) :
    (3 * a).factorial = 3 ^ a * a.factorial * stripped a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring,
      factorial_succ, factorial_succ, factorial_succ, ih, pow_succ, factorial_succ,
      stripped, pair3]
    ring

/-- Cancel the common factor (3^a a!)² over the natural numbers. -/
private theorem triple_identity (a : ℕ) :
    centralBinom (3 * a) * stripped a ^ 2 = centralBinom a * stripped (2 * a) := by
  have hc (t : ℕ) : centralBinom t * t.factorial ^ 2 = (2 * t).factorial := by
    rw [centralBinom_eq_two_mul_choose, sq, ← mul_assoc, two_mul]
    exact Nat.add_choose_mul_factorial_mul_factorial t t
  apply Nat.eq_of_mul_eq_mul_right
    (pow_pos (Nat.mul_pos (pow_pos (by decide : 0 < 3) a) (Nat.factorial_pos a)) 2)
  calc
    _ = centralBinom (3 * a) * (3 * a).factorial ^ 2 := by rw [factorial_triple]; ring
    _ = (2 * (3 * a)).factorial := hc _
    _ = _ := by
      rw [show 2 * (3 * a) = 3 * (2 * a) by ring, factorial_triple, ← hc a,
        mul_comm 2 a, pow_mul]
      ring

/-- The two new pairs in the numerator and the repeated pair in the
denominator differ, after the correction, by an explicit multiple of 27. -/
private theorem pair3_step (a : ℕ) :
    (1 + 9 * a) * pair3 (2 * a) * pair3 (2 * a + 1) ≡
      pair3 a ^ 2 * (1 + 9 * (a + 1)) [MOD 27] := by
  have he : (1 + 9 * a) * pair3 (2 * a) * pair3 (2 * a + 1) =
      pair3 a ^ 2 * (1 + 9 * (a + 1)) +
        27 * (a * pair3 a * (3 * pair3 a + 2 * (a + 1) * (1 + 9 * a))) := by
    unfold pair3
    ring
  rw [he]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

private theorem stripped_double (a : ℕ) :
    stripped (2 * a) ≡ stripped a ^ 2 * (1 + 9 * a) [MOD 27] := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, stripped, stripped,
      show stripped (a + 1) = stripped a * pair3 a by rfl, mul_pow]
    refine ((ih.mul_right (pair3 (2 * a))).mul_right (pair3 (2 * a + 1))).trans ?_
    rw [mul_assoc (stripped a ^ 2) (1 + 9 * a), mul_assoc (stripped a ^ 2),
      mul_assoc (stripped a ^ 2)]
    exact (pair3_step a).mul_left _

/-- The Helou–Terjanian correction at 3, including a = 0. -/
theorem triple (a : ℕ) :
    Nat.centralBinom (3 * a) ≡ Nat.centralBinom a * (1 + 9 * a) [MOD 27] := by
  apply Nat.ModEq.cancel_right_of_coprime
    (show Nat.Coprime 27 (stripped a ^ 2) from (stripped_coprime a).pow 3 2)
  rw [triple_identity, mul_right_comm (centralBinom a) (1 + 9 * a), mul_assoc]
  exact (stripped_double a).mul_left _

#print axioms triple

end WolstenholmeConversePrimePowers.Extension.Ones
