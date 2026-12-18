/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Jacobsthal

/-!
# Chains of Lemma A, prime powers, and the primes `2` and `3`

* `wolstenholme`: `w p ≡ 1 [MOD p ^ 3]` for primes `p ≥ 5` (Lemma A at `n = p`).
* `w_mul_pow_modEq_cube` (Lemma C, Ljunggren-type): `w (m p ^ k) ≡ w m [MOD p ^ 3]`.
* `w_mul_pow_modEq_six`: `w (m p ^ k) ≡ w (m p) [MOD p ^ 6]` for `k ≥ 1`.
* **Corollary 1**: `w (p ^ k) ≡ w p [MOD p ^ 6]`, and the exact `(C_2)`/`(C_3)` tests for
  `p ^ 2` and `p ^ k`, `k ≥ 3`.
* `p = 2`: `w n % 4 ≠ 1` for every `n ≥ 2`, so no even `n ≥ 2` passes `(C_2)` or `(C_3)`;
  `w (2 ^ j o)` is even for odd `o ≥ 3`, so such `n` with `j ≥ 1` fail `(C_1)` too.
* `p = 3`: `w (3 ^ k) ≡ 10 [MOD 243]` for `k ≥ 1`, so `3 ^ k` fails `(C_2)` and `(C_3)` for
  `k ≥ 2` and `(C_1)` for `k ≥ 3`; Lemma C3: `w (m 3 ^ k) ≡ w m [MOD 9]` and
  `w (m 3 ^ k) ≡ w (3 m) [MOD 243]` for `k ≥ 2`.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-! ### Chains for `p ≥ 5` -/

/-- **Wolstenholme's theorem** (1862), as Lemma A at `n = p`: `w p ≡ 1 [MOD p ^ 3]`. -/
theorem wolstenholme {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : w p ≡ 1 [MOD p ^ 3] := by
  have h := lemmaA hp hp5 (a := 1) (n := p) le_rfl (by simp)
  rwa [Nat.div_self hp.pos, w_one, Nat.mul_one] at h

theorem mul_pow_succ_div {p : ℕ} (hp : 0 < p) (m k : ℕ) : m * p ^ (k + 1) / p = m * p ^ k := by
  rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp]

/-- **Lemma C** (Ljunggren-type): for a prime `p ≥ 5` and all `m, k`,
`w (m p ^ k) ≡ w m [MOD p ^ 3]`. -/
theorem w_mul_pow_modEq_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m k : ℕ) :
    w (m * p ^ k) ≡ w m [MOD p ^ 3] := by
  induction k with
  | zero => rw [pow_zero, mul_one]
  | succ k ih =>
    have h := lemmaA hp hp5 (a := k + 1) (n := m * p ^ (k + 1)) (by omega)
      (dvd_mul_left _ _)
    rw [mul_pow_succ_div hp.pos] at h
    exact (h.of_dvd (pow_dvd_pow p (by omega))).trans ih

/-- For `k ≥ 1`: `w (m p ^ k) ≡ w (m p) [MOD p ^ 6]`. -/
theorem w_mul_pow_modEq_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : w (m * p ^ k) ≡ w (m * p) [MOD p ^ 6] := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one]
  | succ k hk ih =>
    have h := lemmaA hp hp5 (a := k + 1) (n := m * p ^ (k + 1)) (by omega)
      (dvd_mul_left _ _)
    rw [mul_pow_succ_div hp.pos] at h
    exact (h.of_dvd (pow_dvd_pow p (by omega))).trans ih

/-- **Corollary 1** (prime powers): `w (p ^ k) ≡ w p [MOD p ^ 6]` for `k ≥ 1`. -/
theorem w_pow_modEq_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    w (p ^ k) ≡ w p [MOD p ^ 6] := by
  simpa using w_mul_pow_modEq_six hp hp5 1 hk

/-- Corollary 1(a): `p ^ 2` passes `(C_2)` iff `p` is a Wolstenholme prime. -/
theorem passesC_sq_two_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PassesC (p ^ 2) 2 ↔ w p ≡ 1 [MOD p ^ 4] := by
  have h : w (p ^ 2) ≡ w p [MOD p ^ 4] :=
    (w_pow_modEq_six hp hp5 (k := 2) (by norm_num)).of_dvd (pow_dvd_pow p (by norm_num))
  unfold PassesC
  rw [← pow_mul]
  exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

/-- Corollary 1(a): `p ^ 2` passes `(C_3)` iff `w p ≡ 1 [MOD p ^ 6]`. -/
theorem passesC_sq_three_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PassesC (p ^ 2) 3 ↔ w p ≡ 1 [MOD p ^ 6] := by
  have h := w_pow_modEq_six hp hp5 (k := 2) (by norm_num)
  unfold PassesC
  rw [← pow_mul]
  exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

/-- Corollary 1(b): for `k ≥ 3` and `r ≥ 2`, `p ^ k` passing `(C_r)` forces
`w p ≡ 1 [MOD p ^ 6]`. -/
theorem passesC_pow_imp {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (h : PassesC (p ^ k) r) : w p ≡ 1 [MOD p ^ 6] := by
  unfold PassesC at h
  rw [← pow_mul] at h
  have h6 : w (p ^ k) ≡ 1 [MOD p ^ 6] := h.of_dvd (pow_dvd_pow p (by nlinarith))
  exact (w_pow_modEq_six hp hp5 (by omega)).symm.trans h6

/-- Corollary 1: any `p ^ k` (`k ≥ 2`) passing `(C_2)` forces `p` to be a Wolstenholme prime. -/
theorem passesC_pow_two_imp_wolstenholme {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 2 ≤ k)
    (h : PassesC (p ^ k) 2) : w p ≡ 1 [MOD p ^ 4] := by
  unfold PassesC at h
  rw [← pow_mul] at h
  have h4 : w (p ^ k) ≡ 1 [MOD p ^ 4] := h.of_dvd (pow_dvd_pow p (by omega))
  exact ((w_pow_modEq_six hp hp5 (by omega)).of_dvd (pow_dvd_pow p (by norm_num))).symm.trans h4

/-- Every `p ^ k` with `1 ≤ k ≤ 3` and `p ≥ 5` prime passes `(C_1)`. -/
theorem passesC_pow_one {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    PassesC (p ^ k) 1 := by
  unfold PassesC
  rw [pow_one]
  have h := (w_pow_modEq_six hp hp5 hk1).of_dvd (pow_dvd_pow p (by norm_num : 3 ≤ 6))
  exact (h.trans (wolstenholme hp hp5)).of_dvd (pow_dvd_pow p hk3)

/-! ### The prime `2` -/

theorem w_two : w 2 = 3 := by decide

theorem w_three : w 3 = 10 := by decide

/-- The `p = 2` step in `ℕ`: for `m ≥ 1`, `w (2 m) ≡ w m (mod 4)` when `m` is even, and
`w (2 m) ≡ -w m (mod 4)` when `m` is odd. -/
theorem w_two_mul_mod_four {m : ℕ} (hm : 1 ≤ m) :
    (Even m → w (2 * m) % 4 = w m % 4) ∧ (Odd m → (w (2 * m) + w m) % 4 = 0) := by
  have h := w_two_mul_zmod_four hm
  constructor
  · intro he
    rw [he.neg_one_pow, one_mul] at h
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  · intro ho
    rw [ho.neg_one_pow, neg_one_mul, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff] at h
    exact Nat.mod_eq_zero_of_dvd h

/-- `w o` is even for odd `o ≥ 3`. -/
theorem two_dvd_w_of_odd {o : ℕ} (ho : Odd o) (h3 : 3 ≤ o) : 2 ∣ w o := by
  obtain ⟨m, rfl⟩ : ∃ m, o = m + 1 := ⟨o - 1, by omega⟩
  have h := succ_mul_w_succ (m := m) (by omega)
  have hev : Even ((m + 1) * w (m + 1)) := by
    rw [h]
    exact ⟨(2 * m + 1) * w m, by ring⟩
  rcases Nat.even_mul.mp hev with h1 | h1
  · exact absurd h1 (Nat.not_even_iff_odd.mpr ho)
  · exact even_iff_two_dvd.mp h1

/-- `w (2 ^ j o)` is even for odd `o ≥ 3` (the case of Kummer's theorem that is used). -/
theorem two_dvd_w_two_pow_mul {o : ℕ} (ho : Odd o) (h3 : 3 ≤ o) (j : ℕ) :
    2 ∣ w (2 ^ j * o) := by
  induction j with
  | zero => simpa using two_dvd_w_of_odd ho h3
  | succ j ih =>
    have hpos : 1 ≤ 2 ^ j * o := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ, mul_assoc, mul_comm (2 : ℕ) o, ← mul_assoc, mul_comm _ 2]
    have h := w_two_mul_mod_four hpos
    rcases Nat.even_or_odd (2 ^ j * o) with he | he
    · have := h.1 he
      omega
    · have := h.2 he
      omega

/-- **`p = 2`:** `w n ≢ 1 (mod 4)` for every `n ≥ 2`. -/
theorem w_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n) : w n % 4 ≠ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ho
    · have hm2 : n = 2 * m := by omega
      subst hm2
      rcases Nat.lt_or_ge m 2 with hm1 | hm1
      · have : m = 1 := by omega
        subst this
        show w 2 % 4 ≠ 1
        rw [w_two]
        norm_num
      · have h := w_two_mul_mod_four (m := m) (by omega)
        rcases Nat.even_or_odd m with he | ho
        · have := ih m (by omega) hm1
          have := h.1 he
          omega
        · have h2 := two_dvd_w_of_odd ho (by
            rcases ho with ⟨c, hc⟩
            omega)
          have := h.2 ho
          omega
    · have := two_dvd_w_of_odd ho (by
        rcases ho with ⟨c, hc⟩
        omega)
      omega

/-- **`p = 2`:** no even `n ≥ 2` passes `(C_r)` for `r ≥ 2`. -/
theorem not_passesC_of_even {n r : ℕ} (hn2 : 2 ∣ n) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ¬ PassesC n r := by
  intro h
  unfold PassesC at h
  obtain ⟨c, rfl⟩ := hn2
  have h4 : 4 ∣ (2 * c) ^ r := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact ⟨2 ^ s * c ^ (2 + s), by ring⟩
  have := (h.of_dvd h4)
  unfold Nat.ModEq at this
  exact w_mod_four_ne_one hn (by omega)

/-- **`p = 2`:** `n = 2 ^ j o` with `j ≥ 1` and odd `o ≥ 3` fails `(C_1)`. -/
theorem not_passesC_one_two_pow_mul {o j : ℕ} (ho : Odd o) (h3 : 3 ≤ o) (hj : 1 ≤ j) :
    ¬ PassesC (2 ^ j * o) 1 := by
  intro h
  unfold PassesC at h
  rw [pow_one] at h
  have h2 : 2 ∣ 2 ^ j * o := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) o
  have := h.of_dvd h2
  have hw := two_dvd_w_two_pow_mul ho h3 j
  unfold Nat.ModEq at this
  omega

/-! ### The prime `3` -/

/-- `w (3 ^ k) ≡ 10 [MOD 243]` for `k ≥ 1`. -/
theorem w_three_pow_modEq {k : ℕ} (hk : 1 ≤ k) : w (3 ^ k) ≡ 10 [MOD 243] := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, w_three]
  | succ k hk ih =>
    have h := lemmaA_three (a := k + 1) (n := 3 ^ (k + 1)) (by omega) dvd_rfl
    rw [show 3 ^ (k + 1) / 3 = 3 ^ k by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]] at h
    have h243 : (243 : ℕ) ∣ 3 ^ (3 * (k + 1) - 1) := by
      rw [show (243 : ℕ) = 3 ^ 5 by norm_num]
      exact pow_dvd_pow 3 (by omega)
    exact (h.of_dvd h243).trans ih

/-- **`p = 3`:** `3 ^ k` fails `(C_r)` whenever `k ≥ 2` and `k r ≥ 3`; in particular
`(C_2)` and `(C_3)` for every `k ≥ 2` and `(C_1)` for every `k ≥ 3`. -/
theorem not_passesC_three_pow {k r : ℕ} (hk : 2 ≤ k) (hkr : 3 ≤ k * r) :
    ¬ PassesC (3 ^ k) r := by
  intro h
  unfold PassesC at h
  rw [← pow_mul] at h
  have h27 : w (3 ^ k) ≡ 1 [MOD 27] :=
    h.of_dvd (by rw [show (27 : ℕ) = 3 ^ 3 by norm_num]; exact pow_dvd_pow 3 hkr)
  have h10 : w (3 ^ k) ≡ 10 [MOD 27] :=
    (w_three_pow_modEq (by omega)).of_dvd (by norm_num)
  have := h10.symm.trans h27
  unfold Nat.ModEq at this
  norm_num at this

/-- **Lemma C3** (first part): `w (m 3 ^ k) ≡ w m [MOD 9]` for all `m, k`. -/
theorem w_mul_three_pow_modEq_nine (m k : ℕ) : w (m * 3 ^ k) ≡ w m [MOD 9] := by
  induction k with
  | zero => rw [pow_zero, mul_one]
  | succ k ih =>
    have h := lemmaA_three (a := k + 1) (n := m * 3 ^ (k + 1)) (by omega) (dvd_mul_left _ _)
    rw [mul_pow_succ_div (p := 3) (by norm_num)] at h
    exact (h.of_dvd (by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
      exact pow_dvd_pow 3 (by omega))).trans ih

/-- **Lemma C3** (second part): `w (m 3 ^ k) ≡ w (3 m) [MOD 243]` for `k ≥ 1`. -/
theorem w_mul_three_pow_modEq (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    w (m * 3 ^ k) ≡ w (3 * m) [MOD 243] := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, mul_comm]
  | succ k hk ih =>
    have h := lemmaA_three (a := k + 1) (n := m * 3 ^ (k + 1)) (by omega) (dvd_mul_left _ _)
    rw [mul_pow_succ_div (p := 3) (by norm_num)] at h
    exact (h.of_dvd (by
      rw [show (243 : ℕ) = 3 ^ 5 by norm_num]
      exact pow_dvd_pow 3 (by omega))).trans ih

end WolstenholmeConversePrimePowers
