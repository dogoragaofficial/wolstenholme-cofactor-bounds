module

public import Extension.StructuralGap

/-!
The first interaction between a leading 1 and a lower block beginning with 1.
For the shifted binomial coefficient, only steps at multiples of p^d can
affect the answer modulo p^(j+1). At the two relevant multiples we can
cancel over the natural numbers before reducing.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension.Weight

open Nat

/-- If the multiplier misses even one of the first d powers, the quotient
retains at least j+1 powers. This also covers steps beyond the first block. -/
private theorem remove_nonmultiple {p d j i z : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hmiss : ¬ p ^ d ∣ i) (h : p ^ (d + j) ∣ i * z) : p ^ (j + 1) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [hp.pow_dvd_iff_le_factorization hi.ne'] at hmiss
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hi.ne' hz),
    Nat.factorization_mul hi.ne' hz, Finsupp.add_apply] at h
  exact (hp.pow_dvd_iff_le_factorization hz).mpr (by omega)

/-- The shifted binomial coefficient is constant modulo p^(j+1) from
each multiple of p^d up to, but excluding, the next one. -/
private theorem choose_interval {p d j N a b : ℕ} (hp : p.Prime)
    (hN : p ^ (d + j) ∣ N) (ha : p ^ d ∣ a) (hab : a ≤ b) (hb : b < a + p ^ d) :
    (N + b).choose b ≡ (N + a).choose a [MOD p ^ (j + 1)] := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hmiss : ¬ p ^ d ∣ b + 1 := by
      intro hd
      have := Nat.le_of_dvd (show 0 < b + 1 - a by omega) (Nat.dvd_sub hd ha)
      omega
    have hdiv : p ^ (d + j) ∣ (b + 1) * (N + b).choose (b + 1) := by
      rw [mul_comm, Nat.choose_succ_right_eq, Nat.add_sub_cancel]
      exact hN.mul_left _
    have hz := remove_nonmultiple hp (Nat.succ_pos b) hmiss hdiv
    rw [← Nat.add_assoc, Nat.choose_succ_succ']
    simpa only [add_zero] using (ih (by omega)).add hz.modEq_zero_nat

/-- Exact jump when the step size a divides the shift N. -/
private theorem choose_jump {N a c : ℕ} (ha : 0 < a) (he : N = c * a) :
    (N + a).choose a = (1 + c) * (N + (a - 1)).choose (a - 1) := by
  subst N
  rw [Nat.choose_mul_add ha.ne', show c * a + a - 1 = c * a + (a - 1) by omega,
    add_comm c 1]

/-- The first jump, followed by any number of steps short of the second jump. -/
private theorem choose_first {p d j b : ℕ} (hp : p.Prime) (c : ℕ)
    (hlo : p ^ d ≤ b) (hhi : b < 2 * p ^ d) :
    (c * p ^ (d + j) + b).choose b ≡ 1 + c * p ^ j [MOD p ^ (j + 1)] := by
  have hd : 0 < p ^ d := pow_pos hp.pos _
  have hN : p ^ (d + j) ∣ c * p ^ (d + j) := dvd_mul_left _ _
  refine (choose_interval hp hN (dvd_refl _) hlo (by omega)).trans ?_
  rw [choose_jump hd (show c * p ^ (d + j) = c * p ^ j * p ^ d by rw [pow_add]; ring)]
  have hs := choose_interval hp hN (dvd_zero _) (Nat.zero_le (p ^ d - 1)) (by omega)
  rw [add_zero, Nat.choose_zero_right] at hs
  simpa only [mul_one] using hs.mul_left (1 + c * p ^ j)

/-- Appending a single 1 at position d+j to a block in [p^d, 3p^d/2)
introduces the factor 1+p^j at the first precision where the blocks interact.
There is no restriction on carries inside the lower block. -/
theorem append_interaction {p d j x : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hj : 1 ≤ j)
    (hlo : p ^ d ≤ x) (hhi : 2 * x < 3 * p ^ d) :
    Nat.centralBinom (p ^ (d + j) + x) ≡
      Nat.centralBinom x * Nat.centralBinom (p ^ (d + j)) * (1 + p ^ j) [MOD p ^ (j + 1)] := by
  have hd : 0 < p ^ d := pow_pos (lt_of_lt_of_le (by decide : 0 < 3) hp3) _
  have hden : (p ^ (d + j) + x).choose x ≡ 1 + p ^ j [MOD p ^ (j + 1)] := by
    simpa only [one_mul] using choose_first (j := j) hp 1 hlo (by omega)
  have hnum : (2 * p ^ (d + j) + 2 * x).choose (2 * x) ≡
      (1 + p ^ j) * (1 + 2 * p ^ j) [MOD p ^ (j + 1)] := by
    refine (choose_interval hp (dvd_mul_left (p ^ (d + j)) 2) (dvd_mul_left (p ^ d) 2)
      (by omega) (by omega)).trans ?_
    rw [choose_jump (show 0 < 2 * p ^ d by omega)
      (show 2 * p ^ (d + j) = p ^ j * (2 * p ^ d) by rw [pow_add]; ring)]
    exact (choose_first (d := d) (j := j) (b := 2 * p ^ d - 1) hp 2
      (by omega) (by omega)).mul_left _
  have hsq : (1 + p ^ j) ^ 2 ≡ 1 + 2 * p ^ j [MOD p ^ (j + 1)] := by
    rw [show (1 + p ^ j) ^ 2 = 1 + 2 * p ^ j + p ^ (j + j) by rw [pow_add]; ring]
    exact Nat.add_modEq_left_iff.mpr (pow_dvd_pow _ (by omega))
  have hu : Nat.Coprime p (1 + p ^ j) :=
    (Nat.coprime_add_iff_left (dvd_pow_self p (by omega : j ≠ 0))).mpr (Nat.coprime_one_right _)
  apply Nat.ModEq.cancel_right_of_coprime (hu.pow (j + 1) 2)
  have h := (hden.pow 2).mul_left (centralBinom (p ^ (d + j) + x))
  rw [centralBinom_join] at h
  refine h.symm.trans ((hnum.mul_left _).trans ?_)
  rw [mul_comm (centralBinom (p ^ (d + j))) (centralBinom x), ← mul_assoc]
  exact hsq.symm.mul_left _

#print axioms append_interaction

end WolstenholmeConversePrimePowers.Extension.Weight
