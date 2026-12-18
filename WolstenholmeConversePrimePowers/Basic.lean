/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-!
# Basic facts about `w n = C(2n - 1, n - 1)`

* `w_zero`, `w_one`, `w_succ`: small values and the shifted form `w (n + 1) = C(2n + 1, n)`.
* `two_mul_w`: `2 * w n = C(2n, n)` for `n ≥ 1`.
* `w_mul_prod`: `w n * ∏_{1 ≤ k < n} k = ∏_{1 ≤ k < n} (n + k)` (the product formula).
* `w_split`: for `p, m ≥ 1`, splitting the product formula for `n = p m` by whether `p ∣ k`
  gives `w (p m) * ∏_{k ∈ K} k = w m * ∏_{k ∈ K} (p m + k)`, where
  `K = K p (p m) = {1 ≤ k < p m : p ∤ k}` (step 1 of Lemma A in `theorem-1.md`).
* `card_K_mul`: `#K p (p m) = p m - m`.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

open Finset

theorem w_zero : w 0 = 1 := by simp [w]

theorem w_one : w 1 = 1 := by simp [w]

theorem w_succ (n : ℕ) : w (n + 1) = (2 * n + 1).choose n := by
  simp only [w, Nat.add_sub_cancel]
  congr 1

/-- `2 * w n` is the central binomial coefficient `C(2n, n)` for `n ≥ 1`. -/
theorem two_mul_w {n : ℕ} (hn : 1 ≤ n) : 2 * w n = Nat.centralBinom n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [w_succ, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ,
    ← Nat.choose_symm_of_eq_add (show 2 * m + 1 = (m + 1) + m by ring)]
  ring

theorem w_pos (n : ℕ) : 0 < w n := Nat.choose_pos (by omega)

/-- `w m ≥ 3` for `m ≥ 2`. -/
theorem three_le_w {m : ℕ} (hm : 2 ≤ m) : 3 ≤ w m := by
  have h2 : Nat.centralBinom 2 < Nat.centralBinom m ∨ m = 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · exact Or.inr h.symm
    · exact Or.inl (Nat.centralBinom_strictMono h)
  have h6 : Nat.centralBinom 2 = 6 := by decide
  have := two_mul_w (n := m) (by omega)
  rcases h2 with h2 | rfl
  · omega
  · omega

/-- `(m + 1) * w (m + 1) = 2 * (2m + 1) * w m` for `m ≥ 1`. -/
theorem succ_mul_w_succ {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) * w (m + 1) = 2 * (2 * m + 1) * w m := by
  have h1 := two_mul_w (n := m + 1) (by omega)
  have h2 := two_mul_w hm
  have h3 := Nat.succ_mul_centralBinom_succ m
  rw [← h1, ← h2] at h3
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  calc 2 * ((m + 1) * w (m + 1)) = (m + 1) * (2 * w (m + 1)) := by ring
    _ = 2 * (2 * m + 1) * (2 * w m) := h3
    _ = 2 * (2 * (2 * m + 1) * w m) := by ring

/-- `w n * (n - 1)! * n! = (2n - 1)!` for `n ≥ 1`. -/
theorem w_mul_factorial {n : ℕ} (hn : 1 ≤ n) :
    w n * (n - 1).factorial * n.factorial = (2 * n - 1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n - 1) (k := n - 1) (by omega)
  rwa [show 2 * n - 1 - (n - 1) = n by omega] at h

/-- The product formula `w n * ∏_{1 ≤ k < n} k = ∏_{1 ≤ k < n} (n + k)` for `n ≥ 1`. -/
theorem w_mul_prod {n : ℕ} (hn : 1 ≤ n) :
    w n * ∏ k ∈ Ico 1 n, k = ∏ k ∈ Ico 1 n, (n + k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hA : ∏ k ∈ Ico 1 (m + 1), k = m.factorial := Finset.prod_Ico_id_eq_factorial m
  have hB : ∏ k ∈ Ico 1 (m + 1), (m + 1 + k) = (m + 1 + 1).ascFactorial m := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.ascFactorial_eq_prod_range, Nat.add_sub_cancel]
    exact Finset.prod_congr rfl (fun i _ => by ring)
  have hC := Nat.factorial_mul_ascFactorial (m + 1) m
  have hW := w_mul_factorial (n := m + 1) hn
  rw [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = m + 1 + m by omega] at hW
  rw [hA, hB]
  have hpos : 0 < (m + 1).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [hC, ← hW]
  ring

/-- The units part of the product formula: `K p n = {1 ≤ k < n : p ∤ k}`. -/
def K (p n : ℕ) : Finset ℕ := (Ico 1 n).filter (fun k => ¬ p ∣ k)

theorem mem_K {p n k : ℕ} : k ∈ K p n ↔ 1 ≤ k ∧ k < n ∧ ¬ p ∣ k := by
  simp [K, and_assoc]

/-- The multiples of `p` in `[1, p m)` are `p j` for `j ∈ [1, m)`. -/
theorem filter_dvd_Ico_eq_image {p m : ℕ} (hp : 0 < p) :
    (Ico 1 (p * m)).filter (fun k => p ∣ k) = (Ico 1 m).image (fun j => p * j) := by
  ext k
  simp only [mem_filter, mem_Ico, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at h1
      · exact hj
    · exact Nat.lt_of_mul_lt_mul_left h2
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
    · nlinarith
    · exact Nat.mul_lt_mul_of_pos_left h2 hp

theorem prod_Ico_split {M : Type*} [CommMonoid M] {p m : ℕ} (hp : 0 < p) (f : ℕ → M) :
    ∏ k ∈ Ico 1 (p * m), f k = (∏ j ∈ Ico 1 m, f (p * j)) * ∏ k ∈ K p (p * m), f k := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Ico 1 (p * m)) (fun k => p ∣ k),
    filter_dvd_Ico_eq_image hp, Finset.prod_image]
  · rfl
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp h

/-- `#K p (p m) = p m - m`. -/
theorem card_K_mul {p m : ℕ} (hp : 0 < p) (hm : 1 ≤ m) : (K p (p * m)).card = p * m - m := by
  have h := Finset.card_filter_add_card_filter_not (s := Ico 1 (p * m))
    (fun k => p ∣ k)
  rw [filter_dvd_Ico_eq_image hp, Finset.card_image_of_injective _
    (fun x y h => Nat.eq_of_mul_eq_mul_left hp h)] at h
  simp only [Nat.card_Ico] at h
  have : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  unfold K
  omega

/-- Step 1 of Lemma A: for `p ≥ 1` and `m ≥ 1`,
`w (p m) * ∏_{k ∈ K} k = w m * ∏_{k ∈ K} (p m + k)` with `K = K p (p m)`. -/
theorem w_split {p m : ℕ} (hp : 0 < p) (hm : 1 ≤ m) :
    w (p * m) * ∏ k ∈ K p (p * m), k = w m * ∏ k ∈ K p (p * m), (p * m + k) := by
  have hn : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := w_mul_prod hn
  rw [prod_Ico_split hp (fun k => k), prod_Ico_split hp (fun k => p * m + k)] at h
  have hm' := w_mul_prod hm
  have e1 : ∏ j ∈ Ico 1 m, p * j = p ^ (m - 1) * ∏ j ∈ Ico 1 m, j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  have e2 : ∏ j ∈ Ico 1 m, (p * m + p * j) = p ^ (m - 1) * ∏ j ∈ Ico 1 m, (m + j) := by
    rw [show (∏ j ∈ Ico 1 m, (p * m + p * j)) = ∏ j ∈ Ico 1 m, (p * (m + j)) from
      Finset.prod_congr rfl (fun j _ => by ring), Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Ico]
  rw [e1, e2, ← hm'] at h
  have hpos : 0 < p ^ (m - 1) * ∏ j ∈ Ico 1 m, j := by
    apply Nat.mul_pos (pow_pos hp _)
    exact Finset.prod_pos (fun j hj => by simp only [mem_Ico] at hj; omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ (m - 1) * (∏ j ∈ Ico 1 m, j) * (w (p * m) * ∏ k ∈ K p (p * m), k)
      = w (p * m) * (p ^ (m - 1) * (∏ j ∈ Ico 1 m, j) * ∏ k ∈ K p (p * m), k) := by ring
    _ = p ^ (m - 1) * (w m * ∏ j ∈ Ico 1 m, j) * ∏ k ∈ K p (p * m), (p * m + k) := h
    _ = p ^ (m - 1) * (∏ j ∈ Ico 1 m, j) * (w m * ∏ k ∈ K p (p * m), (p * m + k)) := by ring

end WolstenholmeConversePrimePowers
