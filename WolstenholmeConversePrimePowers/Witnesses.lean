/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Families
public import Mathlib.Data.Nat.Choose.Lucas

/-!
# Concrete kernel-checked witnesses

All values are computed by `decide +kernel` (kernel reduction with GMP-backed `Nat` literals;
no `native_decide`, no extra axioms), after rewriting `w n` to the factorial quotient
`(2n - 1)! / ((n - 1)! n!)` (`w_eq_div`), never through `Nat.choose`'s Pascal recursion.

* Small values: `w 2 = 3`, `w 4 = 35`, `w 9 = 24310`, `w 12 = 1352078`.
* Lemma A needs `p ≥ 5`: `w 9 ≢ w 3 (mod 3 ^ 6)` and `w 4 ≢ w 2 (mod 2 ^ 6)`;
  while `w 9 ≡ w 3 (mod 3 ^ 5)` as `lemmaA_three` says.
* `noLargeSqFactor_of_le_twelve`: for `2 ≤ m ≤ 12` no `d > 2 m` has `d ^ 2 ∣ w m - 1`.
* `familyT2_le_twelve`: for `2 ≤ m ≤ 12`, every prime `p > m` and every `k ≥ 1`,
  `n = m p ^ k` fails `(C_1)`, `(C_2)` and `(C_3)`.
* `passesC_27173` and `not_passesC_27173_two`: `27173 = 29 · 937` passes `(C_1)` and fails
  `(C_2)` (via Lemma A at `937`, Lemma A at `29`, Lucas' theorem modulo `29` and CRT).
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

theorem w_eq_div {n : ℕ} (hn : 1 ≤ n) :
    w n = (2 * n - 1).factorial / ((n - 1).factorial * n.factorial) := by
  rw [← w_mul_factorial hn, mul_assoc, Nat.mul_div_cancel _ (by positivity)]

theorem w_four : w 4 = 35 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_five : w 5 = 126 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_six : w 6 = 462 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_seven : w 7 = 1716 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_eight : w 8 = 6435 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_nine : w 9 = 24310 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_ten : w 10 = 92378 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_eleven : w 11 = 352716 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_twelve : w 12 = 1352078 := by rw [w_eq_div (by norm_num)]; decide +kernel

/-- Lemma A fails at `p = 3`: `w 9 - w 3 = 24300 = 3 ^ 5 · 100` is not a multiple of `3 ^ 6`. -/
theorem not_w_nine_modEq_w_three : ¬ w 9 ≡ w 3 [MOD 3 ^ 6] := by
  rw [w_nine, w_three]; decide

/-- `lemmaA_three` is sharp at `n = 9`: `w 9 ≡ w 3 [MOD 3 ^ 5]`. -/
theorem w_nine_modEq_w_three : w 9 ≡ w 3 [MOD 3 ^ 5] := by
  rw [w_nine, w_three]; decide

/-- Lemma A fails at `p = 2`: `w 4 - w 2 = 32` is not a multiple of `2 ^ 6`. -/
theorem not_w_four_modEq_w_two : ¬ w 4 ≡ w 2 [MOD 2 ^ 6] := by
  rw [w_four, w_two]; decide

/-! ### Small cofactors `2 ≤ m ≤ 12` -/

/-- A finite search certificate: if `N < B ^ 2` and no `d ∈ (lo, B)` has `d ^ 2 ∣ N`, then no
`d > lo` does. -/
theorem noSq_of_check {N B lo : ℕ} (hN : 0 < N) (hB : N < B * B)
    (hchk : ∀ d, d < B → lo < d → ¬ d ^ 2 ∣ N) : ∀ d, lo < d → ¬ d ^ 2 ∣ N := by
  intro d hd hdvd
  by_cases hdB : d < B
  · exact hchk d hdB hd hdvd
  · have := Nat.le_of_dvd hN hdvd
    have hBd := Nat.mul_le_mul (not_lt.mp hdB) (not_lt.mp hdB)
    nlinarith

theorem noLargeSqFactor_of_check {m N B : ℕ} (hw : w m - 1 = N) (hN : 0 < N)
    (hB : N < B * B) (hchk : ∀ d, d < B → 2 * m < d → ¬ d ^ 2 ∣ N) : NoLargeSqFactor m := by
  intro p _ hp
  rw [hw]
  exact noSq_of_check hN hB hchk p hp

/-- For `2 ≤ m ≤ 12`, no `d > 2 m` (prime or not) has `d ^ 2 ∣ w m - 1`. -/
theorem noLargeSqFactor_of_le_twelve {m : ℕ} (h2 : 2 ≤ m) (h12 : m ≤ 12) :
    NoLargeSqFactor m := by
  interval_cases m
  · exact noLargeSqFactor_of_check (N := 2) (B := 2) (by norm_num [w_two]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 9) (B := 4) (by norm_num [w_three]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 34) (B := 6) (by norm_num [w_four]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 125) (B := 12) (by norm_num [w_five]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 461) (B := 22) (by norm_num [w_six]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 1715) (B := 42) (by norm_num [w_seven]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 6434) (B := 81) (by norm_num [w_eight]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 24309) (B := 156) (by norm_num [w_nine]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 92377) (B := 304) (by norm_num [w_ten]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 352715) (B := 594) (by norm_num [w_eleven]) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact noLargeSqFactor_of_check (N := 1352077) (B := 1163) (by norm_num [w_twelve])
      (by norm_num) (by norm_num) (by decide +kernel)

theorem w_37_mod_9 : w 37 % 9 = 7 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_73_mod_9 : w 73 % 9 = 0 := by rw [w_eq_div (by norm_num)]; decide +kernel
theorem w_53_mod_11 : w 53 % 11 = 0 := by rw [w_eq_div (by norm_num)]; decide +kernel

/-- For an odd cofactor `m ∈ {3, 5, 7, 9, 11}` and a prime `p > m`, `m p` fails `(C_1)`. -/
theorem not_passesC_one_odd_le_eleven {m p : ℕ} (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11)
    (hp : p.Prime) (hmp : m < p) : ¬ PassesC (m * p) 1 := by
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp5' : p < 5 := by omega
    have := hp.two_le
    -- only `m = 3`, `p = 4` survives `interval_cases`
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> interval_cases p
    exact absurd hp (by decide)
  intro h
  obtain ⟨hd, hmodm⟩ := (passesC_one_mul_prime_iff (by omega) hp hp5 hmp).mp h
  have hlt := two_mul_lt_of_dvd_w_sub_one hp (by omega) hmp hd
  have hpd : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hpq =>
    (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · rw [w_three, show 10 - 1 = 3 ^ 2 by norm_num] at hd
    have := hpd 3 Nat.prime_three (hp.dvd_of_dvd_pow hd)
    omega
  · rw [w_five, show 126 - 1 = 5 ^ 3 by norm_num] at hd
    have := hpd 5 (by norm_num) (hp.dvd_of_dvd_pow hd)
    omega
  · rw [w_seven, show 1716 - 1 = 5 * 7 ^ 3 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h5 | h7
    · have := hpd 5 (by norm_num) h5
      omega
    · have := hpd 7 (by norm_num) (hp.dvd_of_dvd_pow h7)
      omega
  · rw [w_nine, show 24310 - 1 = 3 ^ 2 * 37 * 73 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h73
    · rcases (Nat.Prime.dvd_mul hp).mp h with h3 | h37
      · have := hpd 3 Nat.prime_three (hp.dvd_of_dvd_pow h3)
        omega
      · have := hpd 37 (by norm_num) h37
        subst this
        have h9 : w (37 * 3 ^ 2) ≡ w 37 [MOD 9] := w_mul_three_pow_modEq_nine 37 2
        rw [show 37 * 3 ^ 2 = 9 * 37 by norm_num] at h9
        have := h9.symm.trans hmodm
        unfold Nat.ModEq at this
        rw [w_37_mod_9] at this
        norm_num at this
    · have := hpd 73 (by norm_num) h73
      subst this
      have h9 : w (73 * 3 ^ 2) ≡ w 73 [MOD 9] := w_mul_three_pow_modEq_nine 73 2
      rw [show 73 * 3 ^ 2 = 9 * 73 by norm_num] at h9
      have := h9.symm.trans hmodm
      unfold Nat.ModEq at this
      rw [w_73_mod_9] at this
      norm_num at this
  · rw [w_eleven, show 352716 - 1 = 5 * 11 ^ 3 * 53 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h53
    · rcases (Nat.Prime.dvd_mul hp).mp h with h5 | h11
      · have := hpd 5 (by norm_num) h5
        omega
      · have := hpd 11 (by norm_num) (hp.dvd_of_dvd_pow h11)
        omega
    · have := hpd 53 (by norm_num) h53
      subst this
      have h11 : w (53 * 11 ^ 1) ≡ w 53 [MOD 11 ^ 3] :=
        w_mul_pow_modEq_cube (by norm_num) (by norm_num) 53 1
      rw [show 53 * 11 ^ 1 = 11 * 53 by norm_num] at h11
      have := (h11.of_dvd (by norm_num : 11 ∣ 11 ^ 3)).symm.trans hmodm
      unfold Nat.ModEq at this
      rw [w_53_mod_11] at this
      norm_num at this

/-- **Target T2 for `2 ≤ m ≤ 12`, every prime `p > m`, every `k ≥ 1`** (kernel-checked):
`n = m p ^ k` fails `(C_1)`, `(C_2)` and `(C_3)`. -/
theorem familyT2_le_twelve {m p k : ℕ} (h2 : 2 ≤ m) (h12 : m ≤ 12) (hp : p.Prime)
    (hmp : m < p) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 ∧ ¬ PassesC (m * p ^ k) 2 ∧ ¬ PassesC (m * p ^ k) 3 := by
  have hsq := noLargeSqFactor_of_le_twelve h2 h12
  obtain ⟨hC2, hC3⟩ := familyT2_C23_of_noSq h2 hsq hp hmp hk
  refine ⟨?_, hC2, hC3⟩
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [pow_one]
    rcases Nat.even_or_odd m with he | ho
    · have := not_passesC_one_of_even_mul (k := 1) (by omega) he hp (by omega) le_rfl
      rwa [pow_one] at this
    · apply not_passesC_one_odd_le_eleven _ hp hmp
      rcases ho with ⟨c, hc⟩
      omega
  · exact familyT2prime_C1_of_noSq h2 hsq hp hmp hk2

/-! ### `27173 = 29 · 937` -/

theorem w_29_mod_937 : w 29 % 937 = 1 := by rw [w_eq_div (by norm_num)]; decide +kernel

theorem w_29_mod_937_sq : w 29 % 937 ^ 2 = 175220 := by
  rw [w_eq_div (by norm_num)]; decide +kernel

/-- `w 937 ≡ 1 (mod 29)`, by Lucas' theorem: `C(1873, 936) ≡ C(17, 8) C(64, 32) (mod 29)`. -/
theorem w_937_mod_29 : w 937 ≡ 1 [MOD 29] := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have hw : w 937 = Nat.choose 1873 936 := rfl
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 1873) (k := 936) (p := 29)
  rw [hw]
  refine hl.trans ?_
  rw [show 1873 % 29 = 17 by norm_num, show 936 % 29 = 8 by norm_num,
    show 1873 / 29 = 64 by norm_num, show 936 / 29 = 32 by norm_num,
    Nat.choose_eq_factorial_div_factorial (by norm_num : 8 ≤ 17),
    Nat.choose_eq_factorial_div_factorial (by norm_num : 32 ≤ 64)]
  decide +kernel

/-- `27173 = 29 · 937` passes `(C_1)`: `w 27173 ≡ 1 (mod 27173)`. -/
theorem passesC_27173 : PassesC 27173 1 := by
  have h937 : w (29 * 937 ^ 1) ≡ w 29 [MOD 937 ^ 3] :=
    w_mul_pow_modEq_cube (by norm_num) (by norm_num) 29 1
  have h29 : w (937 * 29 ^ 1) ≡ w 937 [MOD 29 ^ 3] :=
    w_mul_pow_modEq_cube (by norm_num) (by norm_num) 937 1
  rw [show 29 * 937 ^ 1 = 27173 by norm_num] at h937
  rw [show 937 * 29 ^ 1 = 27173 by norm_num] at h29
  have a : w 27173 ≡ 1 [MOD 937] :=
    (h937.of_dvd (by norm_num : 937 ∣ 937 ^ 3)).trans
      (show w 29 ≡ 1 [MOD 937] from w_29_mod_937)
  have b : w 27173 ≡ 1 [MOD 29] :=
    (h29.of_dvd (by norm_num : 29 ∣ 29 ^ 3)).trans w_937_mod_29
  have hc := (Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num) : Nat.Coprime 29 937)).mp
    ⟨b, a⟩
  rw [show (29 : ℕ) * 937 = 27173 by norm_num] at hc
  unfold PassesC
  rw [pow_one]
  exact hc

/-- `27173` fails `(C_2)`: modulo `937 ^ 2`, `w 27173 ≡ w 29 ≡ 175220`. -/
theorem not_passesC_27173_two : ¬ PassesC 27173 2 := by
  intro h
  unfold PassesC at h
  have h937 : w (29 * 937 ^ 1) ≡ w 29 [MOD 937 ^ 3] :=
    w_mul_pow_modEq_cube (by norm_num) (by norm_num) 29 1
  rw [show 29 * 937 ^ 1 = 27173 by norm_num] at h937
  have h1 : w 27173 ≡ 1 [MOD 937 ^ 2] := h.of_dvd (by norm_num)
  have h2 := (h937.of_dvd (by norm_num : 937 ^ 2 ∣ 937 ^ 3)).symm.trans h1
  unfold Nat.ModEq at h2
  rw [w_29_mod_937_sq] at h2
  norm_num at h2

/-- `27173` is composite. -/
theorem not_prime_27173 : ¬ Nat.Prime 27173 := by norm_num

end WolstenholmeConversePrimePowers
