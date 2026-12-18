module

public import Extension.StructuralGap

/-!
Arbitrarily late failure at 3. An odd number of sufficiently separated ternary
ones can realize every residue congruent to 1 modulo 3 for w(n), at any precision.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

open Nat

/-- Concatenate j copies of a block a in base p, starting every g positions. -/
def spacedCopies (p g a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => spacedCopies p g a j * p ^ g + a

theorem centralBinom_copies {p d k e a g l : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdk : d ≤ k) (he : e + (if p = 3 then 1 else 0) ≤ 3 * (d + 1))
    (ha : a < p ^ (l + 1)) (hg : l + e ≤ g) (j : ℕ) :
    centralBinom (spacedCopies p g a j * p ^ k) ≡
      centralBinom (a * p ^ d) ^ j [MOD p ^ e] := by
  induction j generalizing k with
  | zero => simp [spacedCopies, Nat.ModEq.refl]
  | succ j ih =>
    rw [spacedCopies, pow_succ]
    exact (centralBinom_two_blocks hp hp3 hdk he ha hg).trans
      ((ih (k := d) le_rfl).mul_right _)

private theorem cube_lift {a s : ℕ} (h : a ≡ 1 + 3 * s [MOD 9 * s]) :
    a ^ 3 ≡ 1 + 9 * s [MOD 27 * s] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  push_cast at h ⊢
  obtain ⟨z, hz⟩ := h
  have ha : (a : ℤ) = 1 + 3 * s * (1 - 3 * z) := by linear_combination -hz
  refine ⟨z - s * (1 - 3 * z) ^ 2 - (s : ℤ) ^ 2 * (1 - 3 * z) ^ 3, ?_⟩
  rw [ha]
  ring

/-- The order of u² gains a factor of three at each step. -/
theorem ternary_power_step {u : ℕ} (hu : u ≡ 2 [MOD 9]) (e : ℕ) :
    (u ^ 2) ^ (3 ^ e) ≡ 1 + 3 ^ (e + 1) [MOD 3 ^ (e + 2)] := by
  induction e with
  | zero =>
    rw [pow_zero, pow_one]
    exact hu.pow 2
  | succ e ih =>
    rw [pow_succ' 3 e, mul_comm 3 (3 ^ e), pow_mul]
    rw [show 3 ^ (e + 1) = 3 * 3 ^ e by ring, show 3 ^ (e + 2) = 9 * 3 ^ e by ring] at ih
    rw [show 3 ^ (e + 1 + 1) = 9 * 3 ^ e by ring,
      show 3 ^ (e + 1 + 2) = 27 * 3 ^ e by ring]
    exact cube_lift ih

/-- Correct one new ternary digit using a multiplier with known first nonzero digit. -/
private theorem correction_digit {a y s : ℕ} (ha : a ≡ 2 [MOD 3])
    (h : a ≡ y [MOD 3 * s]) :
    ∃ j : ℕ, a * (1 + 3 * s) ^ j ≡ y [MOD 9 * s] := by
  have hlin (j : ℕ) (hj : j ≤ 2) : (1 + 3 * s) ^ j ≡ 1 + 3 * s * j [MOD 9 * s] := by
    interval_cases j
    · simp [Nat.ModEq.refl]
    · simp [Nat.ModEq.refl]
    · rw [Nat.modEq_iff_dvd]
      push_cast
      exact ⟨-(s : ℤ), by ring⟩
  rw [Nat.modEq_iff_dvd] at h ha
  push_cast at h ha
  obtain ⟨z, hz⟩ := h
  obtain ⟨v, hv⟩ := ha
  have hd : ∃ j : ℕ, j ≤ 2 ∧ (3 : ℤ) ∣ z - 2 * j := by
    rcases (show z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 by omega) with hz0 | hz1 | hz2
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
  obtain ⟨j, hj, t, ht⟩ := hd
  refine ⟨j, ((hlin j hj).mul_left a).trans ?_⟩
  rw [Nat.modEq_iff_dvd]
  push_cast
  refine ⟨t + v * j, ?_⟩
  linear_combination hz + 3 * (s : ℤ) * ht + 3 * (s : ℤ) * j * hv

/-- A direct induction on the precision. The exponent is odd and at least three. -/
theorem ternary_power_surjective {u y : ℕ} (hu : u ≡ 2 [MOD 9]) (hy : y ≡ 2 [MOD 3])
    (e : ℕ) : ∃ t : ℕ, u ^ (2 * t + 3) ≡ y [MOD 3 ^ (e + 1)] := by
  induction e with
  | zero =>
    refine ⟨0, ?_⟩
    exact ((hu.of_dvd (by decide : 3 ∣ 9)).pow 3).trans
      ((show 2 ^ 3 ≡ 2 [MOD 3] by decide).trans hy.symm)
  | succ e ih =>
    obtain ⟨t, ht⟩ := ih
    have hu' := ternary_power_step hu e
    have ha := (ht.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero e))).trans hy
    rw [show 3 ^ (e + 1) = 3 * 3 ^ e by ring] at ht hu'
    rw [show 3 ^ (e + 2) = 9 * 3 ^ e by ring] at hu'
    obtain ⟨j, hj⟩ := correction_digit ha ht
    refine ⟨t + 3 ^ e * j, ?_⟩
    rw [show 2 * (t + 3 ^ e * j) + 3 = 2 * t + 3 + 2 * 3 ^ e * j by ring,
      pow_add u (2 * t + 3), pow_mul u (2 * 3 ^ e), pow_mul u 2,
      show 3 ^ (e + 1 + 1) = 9 * 3 ^ e by ring]
    exact ((hu'.pow j).mul_left _).trans hj

/-- Fix the number of copies first. Every spacing and shift above the two
thresholds then works simultaneously. The equality is only local at 3. -/
theorem sparse_ternary_surjective_at {y d e : ℕ} (hy : y ≡ 1 [MOD 3])
    (hd : e + 2 ≤ 3 * (d + 1)) :
    ∃ t : ℕ, ∀ g k : ℕ, e + 1 ≤ g → d ≤ k →
      w (spacedCopies 3 g 1 (2 * t + 3) * 3 ^ k) ≡ y [MOD 3 ^ (e + 1)] := by
  have hu : centralBinom (1 * 3 ^ d) ≡ 2 [MOD 9] := by
    rw [← two_mul_w (show 0 < 1 * 3 ^ d by positivity)]
    simpa only [w_one, mul_one] using (w_mul_three_pow_modEq_nine 1 d).mul_left 2
  obtain ⟨t, ht⟩ := ternary_power_surjective hu
    (show 2 * y ≡ 2 [MOD 3] by simpa only [mul_one] using hy.mul_left 2) e
  refine ⟨t, ?_⟩
  intro g k hg hk
  have h := centralBinom_copies (p := 3) (a := 1) (l := 0) (e := e + 1)
    Nat.prime_three le_rfl hk (by simp only [ite_true]; omega) (by decide) (by omega : 0 + (e + 1) ≤ g) (2 * t + 3)
  have hn : 0 < spacedCopies 3 g 1 (2 * t + 3) * 3 ^ k := by
    rw [spacedCopies]
    positivity
  rw [← two_mul_w hn] at h
  exact Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_left _) (h.trans ht)

theorem sparse_ternary_surjective {y : ℕ} (hy : y ≡ 1 [MOD 3]) (e : ℕ) :
    ∃ t : ℕ, ∀ g k : ℕ, e + 1 ≤ g → e ≤ k →
      w (spacedCopies 3 g 1 (2 * t + 3) * 3 ^ k) ≡ y [MOD 3 ^ (e + 1)] :=
  sparse_ternary_surjective_at hy (by omega : e + 2 ≤ 3 * (e + 1))

theorem spacedCopies_unit {g : ℕ} (hg : 1 ≤ g) (j : ℕ) :
    spacedCopies 3 g 1 (j + 1) ≡ 1 [MOD 3] := by
  rw [spacedCopies]
  exact Nat.add_modEq_right_iff.mpr ((dvd_pow_self 3 (by omega : g ≠ 0)).mul_left _)

/-- Hold the exact exponent k of 3 fixed and vary the cofactor. Every target
congruent to one mod 3 is realized at the *full* 3-part of the cubic modulus. -/
theorem sparse_ternary_full_local {k y : ℕ} (hk : 1 ≤ k) (hy : y ≡ 1 [MOD 3]) :
    ∃ t : ℕ, ∀ g : ℕ, 3 * k ≤ g →
      let m := spacedCopies 3 g 1 (2 * t + 3)
      m ≡ 1 [MOD 3] ∧ w (m * 3 ^ k) ≡ y [MOD 3 ^ (3 * k)] := by
  obtain ⟨t, ht⟩ := sparse_ternary_surjective_at hy
    (by omega : 3 * k - 1 + 2 ≤ 3 * (k + 1))
  refine ⟨t, ?_⟩
  intro g hg
  dsimp only
  refine ⟨spacedCopies_unit (by omega : 1 ≤ g) (2 * t + 2), ?_⟩
  simpa only [show 3 * k - 1 + 1 = 3 * k by omega] using ht g k (by omega) le_rfl

/-- At every exact 3-adic order k there are cofactors whose first failing
3-adic digit is the last one required by C₃. -/
theorem sparse_ternary_last_digit {k : ℕ} (hk : 1 ≤ k) :
    ∃ t : ℕ, ∀ g : ℕ, 3 * k ≤ g →
      let m := spacedCopies 3 g 1 (2 * t + 3)
      m ≡ 1 [MOD 3] ∧ w (m * 3 ^ k) ≡ 1 [MOD 3 ^ (3 * k - 1)] ∧
        ¬ w (m * 3 ^ k) ≡ 1 [MOD 3 ^ (3 * k)] ∧ ¬ PassesC (m * 3 ^ k) 3 := by
  have hy : 1 + 3 ^ (3 * k - 1) ≡ 1 [MOD 3] :=
    Nat.add_modEq_left_iff.mpr (dvd_pow_self _ (by omega))
  obtain ⟨t, ht⟩ := sparse_ternary_full_local hk hy
  refine ⟨t, ?_⟩
  intro g hg
  dsimp only
  obtain ⟨hu, hw⟩ := ht g hg
  have hf : ¬ w (spacedCopies 3 g 1 (2 * t + 3) * 3 ^ k) ≡ 1 [MOD 3 ^ (3 * k)] := by
    intro h
    have hd := Nat.add_modEq_left_iff.mp (hw.symm.trans h)
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ (by decide : 1 < (3 : ℕ))
      (show 3 * k - 1 < 3 * k by omega))) hd
  refine ⟨hu, (hw.of_dvd (pow_dvd_pow 3 (by omega : 3 * k - 1 ≤ 3 * k))).trans
    (Nat.add_modEq_left_iff.mpr dvd_rfl), hf, ?_⟩
  intro hc
  apply hf
  apply Nat.ModEq.of_dvd _ hc
  rw [mul_pow, ← pow_mul, mul_comm k 3]
  exact dvd_mul_left _ _

/-- For each e ≥ 1, an infinite family with exactly e factors of 3 in w(n)−1.
In particular even C₁ fails when k ≥ e+1, despite agreement modulo 3^e. -/
theorem sparse_ternary_exact_failure {e : ℕ} (he : 1 ≤ e) :
    ∃ t : ℕ, ∀ g k r : ℕ, e + 1 ≤ g → e ≤ k → e + 1 ≤ k * r →
      let n := spacedCopies 3 g 1 (2 * t + 3) * 3 ^ k
      w n ≡ 1 [MOD 3 ^ e] ∧ ¬ w n ≡ 1 [MOD 3 ^ (e + 1)] ∧ ¬ PassesC n r := by
  have hy : 1 + 3 ^ e ≡ 1 [MOD 3] :=
    Nat.add_modEq_left_iff.mpr (dvd_pow_self _ (by omega))
  obtain ⟨t, ht⟩ := sparse_ternary_surjective hy e
  refine ⟨t, ?_⟩
  intro g k r hg hk hkr
  dsimp only
  have hw := ht g k hg hk
  have hf : ¬ w (spacedCopies 3 g 1 (2 * t + 3) * 3 ^ k) ≡ 1 [MOD 3 ^ (e + 1)] := by
    intro h
    have hd := Nat.add_modEq_left_iff.mp (hw.symm.trans h)
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ (by decide : 1 < (3 : ℕ))
      (show e < e + 1 by omega))) hd
  refine ⟨(hw.of_dvd (pow_dvd_pow 3 (by omega : e ≤ e + 1))).trans
    (Nat.add_modEq_left_iff.mpr dvd_rfl), hf, ?_⟩
  intro hc
  apply hf
  apply Nat.ModEq.of_dvd _ hc
  rw [mul_pow, ← pow_mul]
  exact (pow_dvd_pow 3 hkr).mul_left _

#print axioms centralBinom_copies
#print axioms ternary_power_surjective
#print axioms sparse_ternary_surjective
#print axioms sparse_ternary_full_local
#print axioms sparse_ternary_last_digit
#print axioms sparse_ternary_exact_failure

end WolstenholmeConversePrimePowers.Extension
