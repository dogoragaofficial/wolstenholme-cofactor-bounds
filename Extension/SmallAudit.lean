/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extension.Small141

/-!
# Boundary checks and limits of the small-prime argument

The precision tests can fail without a solution. Two actual solutions show why
the cofactor interval cannot simply be dropped, even in the branch `p < m`.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

example : ¬ PassesC (141 * 2 ^ 1) 1 :=
  smallPrime (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)

example : ¬ PassesC (250 * 241 ^ 5) 1 :=
  smallFive (by decide) (by decide) (tdPrime_sound (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide)

example : ¬ PassesC (169 * 7 ^ 2) 1 :=
  smallFive (by decide) (by decide) (tdPrime_sound (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide)

example : ¬ PassesC (247 * 3 ^ 1) 1 :=
  smallThree (by decide) (by decide) (by decide) (by decide)

theorem cubic_screen_fails : 7 ^ 3 ∣ w 701 - 1 := by
  rw [w_eq_wFast (by decide : 1 ≤ 701)]
  decide +kernel

theorem nine_screen_fails : 3 ^ 2 ∣ w 1093 - 1 := by
  rw [w_eq_wFast (by decide : 1 ≤ 1093)]
  decide +kernel

/-- An extra digit of precision at `m*p` handles a failed cutoff at `m`. -/
theorem fourthDigit {m p k : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hrest : (List.range' 1 3).all (fun j => smallWitness m (p ^ j)) = true)
    (h4 : wFast (m * p) % (p ^ 4) ≠ 1) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 := by
  rcases Nat.lt_or_ge k 4 with h | h
  · exact smallWitness_sound (List.all_eq_true.mp hrest k (List.mem_range'_1.mpr ⟨hk, h⟩))
  have hs : w (m * p ^ k) ≡ w (m * p) [MOD p ^ 4] := by
    by_cases h3 : p = 3
    · subst p
      rw [mul_comm m 3]
      exact (w_mul_three_pow_modEq m hk).of_dvd (by decide)
    · have h4' : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
      exact (w_mul_pow_modEq_six hp (by omega) m hk).of_dvd (pow_dvd_pow p (by decide))
  intro hc
  unfold PassesC at hc
  rw [pow_one] at hc
  have ht := hs.symm.trans (hc.of_dvd (Dvd.dvd.mul_left (pow_dvd_pow p h) m))
  unfold Nat.ModEq at ht
  have hb : 1 < p ^ 4 := Nat.one_lt_pow (by decide) hp.one_lt
  rw [Nat.mod_eq_of_lt hb, w_eq_wFast (show 1 ≤ m * p from Nat.mul_pos hm hp.pos)] at ht
  exact h4 ht

theorem no701 {k : ℕ} (hk : 1 ≤ k) : ¬ PassesC (701 * 7 ^ k) 1 :=
  fourthDigit (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hk

theorem no737 {k : ℕ} (hk : 1 ≤ k) : ¬ PassesC (737 * 7 ^ k) 1 :=
  fourthDigit (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hk

theorem no1093 {k : ℕ} (hk : 1 ≤ k) : ¬ PassesC (1093 * 3 ^ k) 1 :=
  fourthDigit (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hk

/-- Two distinct primes suffice for the two local Lucas tests to determine `C₁`. -/
theorem passesC_pair_of_lucas {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : Nat.Coprime a b)
    (hra : lucasMod a (2 * (a * b) - 1) (a * b - 1) = 1)
    (hrb : lucasMod b (2 * (a * b) - 1) (a * b - 1) = 1) :
    PassesC (a * b) 1 := by
  unfold PassesC
  rw [pow_one, ← Nat.modEq_and_modEq_iff_modEq_mul hab]
  rw [lucasMod_eq ha] at hra
  rw [lucasMod_eq hb] at hrb
  unfold w Nat.ModEq
  rw [Nat.mod_eq_of_lt ha.one_lt, Nat.mod_eq_of_lt hb.one_lt]
  exact ⟨hra, hrb⟩

/-- The familiar exception 27173 reappears with the two factors reversed. -/
theorem reversed_27173 : PassesC (937 * 29) 1 :=
  passesC_pair_of_lucas (tdPrime_sound (by decide +kernel)) (tdPrime_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A different exception, 2001341, also has an admissible smaller prime. -/
theorem reversed_2001341 : PassesC (2543 * 787) 1 :=
  passesC_pair_of_lucas (tdPrime_sound (by decide +kernel)) (tdPrime_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms smallWitness_sound
#print axioms smallDivisor
#print axioms smallCheck_sound
#print axioms smallRow_sound
#print axioms smallTable
#print axioms smallPrime
#print axioms smallFive
#print axioms smallThree
#print axioms Audit141.certs_ok
#print axioms Audit141.product_eq
#print axioms Audit141.factors_ok
#print axioms cofactor141_all
#print axioms cubic_screen_fails
#print axioms nine_screen_fails
#print axioms fourthDigit
#print axioms no701
#print axioms no737
#print axioms no1093
#print axioms passesC_pair_of_lucas
#print axioms reversed_27173
#print axioms reversed_2001341

end WolstenholmeConversePrimePowers.Extension
