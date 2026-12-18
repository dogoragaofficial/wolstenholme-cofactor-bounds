module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic

/-!
Separated blocks in a central binomial coefficient, with arbitrary prime-power precision.
The short gap at the boundary is handled by recovering a factor of p from a carry.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

open Nat

/-- A small multiplier can absorb at most l powers of p. -/
theorem remove_small_multiplier {p i z l e : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hi' : i < p ^ (l + 1)) (h : p ^ (l + e) ∣ i * z) : p ^ e ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hlim : i.factorization p < l + 1 := by
    by_contra! hle
    exact hi'.not_ge (Nat.le_of_dvd hi ((hp.pow_dvd_iff_le_factorization hi.ne').mpr hle))
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hi.ne' hz),
    Nat.factorization_mul hi.ne' hz, Finsupp.add_apply] at h
  exact (hp.pow_dvd_iff_le_factorization hz).mpr (by omega)

/-- A binomial coefficient with all top shifts divisible by p^(l+e). -/
theorem choose_shift_one {p l e x b : ℕ} (hp : p.Prime)
    (hx : p ^ (l + e) ∣ x) (hb : b < p ^ (l + 1)) :
    (x + b).choose b ≡ 1 [MOD p ^ e] := by
  induction b with
  | zero => rw [Nat.choose_zero_right]
  | succ b ih =>
    have hdiv : p ^ (l + e) ∣ (b + 1) * (x + b).choose (b + 1) := by
      rw [mul_comm, Nat.choose_succ_right_eq, Nat.add_sub_cancel]
      exact hx.mul_left _
    have hz := remove_small_multiplier hp (Nat.succ_pos b) hb hdiv
    rw [← Nat.add_assoc, Nat.choose_succ_succ']
    simpa only [add_zero] using (ih (by omega)).add hz.modEq_zero_nat

/-- Exact factorial cancellation, before any reduction modulo a prime. -/
theorem centralBinom_join (x b : ℕ) :
    centralBinom (x + b) * (x + b).choose b ^ 2 =
      centralBinom x * centralBinom b * (2 * x + 2 * b).choose (2 * b) := by
  have hc (t : ℕ) : centralBinom t * t.factorial * t.factorial = (2 * t).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.add_choose_mul_factorial_mul_factorial t t
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (x.factorial * b.factorial) ^ 2 by
    exact pow_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) _)
  calc
    _ = centralBinom (x + b) * ((x + b).choose b * x.factorial * b.factorial) *
          ((x + b).choose b * x.factorial * b.factorial) := by ring
    _ = (2 * (x + b)).factorial := by rw [Nat.add_choose_mul_factorial_mul_factorial, hc]
    _ = (2 * x + 2 * b).choose (2 * b) * (centralBinom x * x.factorial * x.factorial) *
          (centralBinom b * b.factorial * b.factorial) := by
      rw [hc, hc, Nat.add_choose_mul_factorial_mul_factorial, mul_add]
    _ = _ := by ring

/-- A carry across any specified cut forces divisibility by p. -/
theorem dvd_centralBinom_of_carry {p n i : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    (hc : p ^ i ≤ 2 * (n % p ^ i)) : p ∣ centralBinom n := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero (Nat.le_add_left _ _)),
    Nat.factorization_choose' (b := Nat.log p (n + n) + i + 1) hp (by omega)]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hi, by omega⟩, by rwa [← two_mul]⟩⟩

/-- The lower block b has at most l+1 digits. Leaving e-1 zeros between blocks
is sufficient for multiplication modulo p^e, even if doubling b has a carry. -/
theorem centralBinom_blocks {p l e x b : ℕ} (hp : p.Prime)
    (hx : p ^ (l + e) ∣ x) (hb : b < p ^ (l + 1)) :
    centralBinom (x + b) ≡ centralBinom x * centralBinom b [MOD p ^ e] := by
  have hleft := ((choose_shift_one hp hx hb).pow 2).mul_left (centralBinom (x + b))
  rw [one_pow, mul_one, centralBinom_join] at hleft
  refine hleft.symm.trans ?_
  by_cases hsmall : 2 * b < p ^ (l + 1)
  · simpa only [mul_one] using
      (choose_shift_one hp (hx.mul_left 2) hsmall).mul_left (centralBinom x * centralBinom b)
  cases e with
  | zero => exact Nat.modEq_one
  | succ e =>
    have hc : p ∣ centralBinom b :=
      dvd_centralBinom_of_carry (i := l + 1) hp (by omega)
        (by rw [Nat.mod_eq_of_lt hb]; omega)
    have hwide : 2 * b < p ^ (l + 1 + 1) := by
      rw [pow_succ' p (l + 1)]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (by decide)) (Nat.mul_le_mul_right _ hp.two_le)
    rw [show l + (e + 1) = l + 1 + e by omega] at hx
    have hright := choose_shift_one hp (hx.mul_left 2) hwide
    obtain ⟨z, hz⟩ := hc.mul_left (centralBinom x)
    rw [hz, mul_assoc, pow_succ' p e]
    simpa only [mul_one] using (hright.mul_left z).mul_left' p

#print axioms centralBinom_blocks

end WolstenholmeConversePrimePowers.Extension
