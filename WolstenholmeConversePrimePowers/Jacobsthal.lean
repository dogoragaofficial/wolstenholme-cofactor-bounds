/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lemma A: Jacobsthal's congruence at `(2m, m)`, by the elementary route of `theorem-1.md`

For a prime `p` dividing `n`, write `K = {1 ≤ k < n : p ∤ k}`. Step 1 (`w_split`) gives
`w n * ∏_K k = w (n / p) * ∏_K (n + k)`. In `ZMod M` with every `k ∈ K` a unit:

* `prod_add_eq`: if `n ^ 4 = 0` and `n ^ 2 * Σ_K k⁻² = 0` then
  `∏_K (n + k) = (-1) ^ #K * ∏_K k`. (Pair `∏ (n + k)` with `∏ (n - k) = ∏ k`, the involution
  `k ↦ n - k`, and expand `∏ (n² - k²) = ∏ (-k²) · ∏ (1 - n² k⁻²)` modulo `n⁴`.)
* `three_mul_sum_K_invSq`: for an odd prime `p` with `p ^ a ∣ n`,
  `3 * Σ_K k⁻² = 0` in `ZMod (p ^ a)` (power sums of unit squares, step 3 of the proof:
  multiplying by `2` permutes the units, so `S = 4 S`).

Consequences:

* `lemmaA` (`p ≥ 5`, `p ^ a ∣ n`): `w n ≡ w (n / p) [MOD p ^ (3 a)]`.
* `lemmaA_three` (`p = 3`, `3 ^ a ∣ n`): `w n ≡ w (n / 3) [MOD 3 ^ (3 a - 1)]`.
* `w_two_mul_zmod_four`: `w (2 m) = (-1) ^ m * w m` in `ZMod 4`.

No `p`-adic analysis is used.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

open Finset

/-- Expansion modulo `t ^ 2`: `∏ (1 + t f i) = 1 + t Σ f i + t ^ 2 c`. -/
theorem prod_one_add_mul {R : Type*} [CommRing R] (s : Finset ℕ) (t : R) (f : ℕ → R) :
    ∃ c : R, ∏ i ∈ s, (1 + t * f i) = 1 + t * ∑ i ∈ s, f i + t ^ 2 * c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + f a * ∑ i ∈ s, f i + t * f a * c, ?_⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hc]
    ring

/-- The key product identity in `ZMod M`. -/
theorem prod_add_eq {M n : ℕ} (S : Finset ℕ)
    (hunit : ∀ k ∈ S, IsUnit (k : ZMod M))
    (hinv : ∀ k ∈ S, k ≤ n ∧ n - k ∈ S)
    (hn4 : (n : ZMod M) ^ 4 = 0)
    (hsum : (n : ZMod M) ^ 2 * ∑ k ∈ S, ((k : ZMod M)⁻¹) ^ 2 = 0) :
    ∏ k ∈ S, ((n : ZMod M) + k) = (-1) ^ S.card * ∏ k ∈ S, (k : ZMod M) := by
  have hY : IsUnit (∏ k ∈ S, (k : ZMod M)) := IsUnit.prod_iff.mpr hunit
  have ha : ∏ k ∈ S, ((n : ZMod M) - k) = ∏ k ∈ S, (k : ZMod M) := by
    refine Finset.prod_nbij' (fun k => n - k) (fun k => n - k) (fun k hk => (hinv k hk).2)
      (fun k hk => (hinv k hk).2) (fun k hk => Nat.sub_sub_self (hinv k hk).1)
      (fun k hk => Nat.sub_sub_self (hinv k hk).1) (fun k hk => ?_)
    rw [Nat.cast_sub (hinv k hk).1]
  have hc : ∀ k ∈ S, ((n : ZMod M) + k) * ((n : ZMod M) - k) =
      (-(k : ZMod M) ^ 2) * (1 + (-(n : ZMod M) ^ 2) * ((k : ZMod M)⁻¹) ^ 2) := by
    intro k hk
    have h1 := ZMod.mul_inv_of_unit _ (hunit k hk)
    linear_combination (-(n : ZMod M) ^ 2 * (1 + (k : ZMod M) * (k : ZMod M)⁻¹)) * h1
  obtain ⟨c, hcexp⟩ := prod_one_add_mul S (-(n : ZMod M) ^ 2) (fun k => ((k : ZMod M)⁻¹) ^ 2)
  have hprod1 : ∏ k ∈ S, (1 + (-(n : ZMod M) ^ 2) * ((k : ZMod M)⁻¹) ^ 2) = 1 := by
    rw [hcexp]
    have h4 : (-(n : ZMod M) ^ 2) ^ 2 = 0 := by
      rw [neg_sq, ← pow_mul]
      exact hn4
    rw [h4, zero_mul, add_zero, neg_mul, hsum, neg_zero, add_zero]
  have hneg : ∏ k ∈ S, (-(k : ZMod M) ^ 2) = (-1) ^ S.card * (∏ k ∈ S, (k : ZMod M)) ^ 2 := by
    rw [Finset.prod_neg, Finset.prod_pow]
  have key : (∏ k ∈ S, ((n : ZMod M) + k)) * ∏ k ∈ S, (k : ZMod M) =
      ((-1) ^ S.card * ∏ k ∈ S, (k : ZMod M)) * ∏ k ∈ S, (k : ZMod M) := by
    calc (∏ k ∈ S, ((n : ZMod M) + k)) * ∏ k ∈ S, (k : ZMod M)
        = (∏ k ∈ S, ((n : ZMod M) + k)) * ∏ k ∈ S, ((n : ZMod M) - k) := by rw [ha]
      _ = ∏ k ∈ S, (((n : ZMod M) + k) * ((n : ZMod M) - k)) := by
          rw [Finset.prod_mul_distrib]
      _ = ∏ k ∈ S, ((-(k : ZMod M) ^ 2) *
            (1 + (-(n : ZMod M) ^ 2) * ((k : ZMod M)⁻¹) ^ 2)) := Finset.prod_congr rfl hc
      _ = (-1) ^ S.card * (∏ k ∈ S, (k : ZMod M)) ^ 2 := by
          rw [Finset.prod_mul_distrib, hprod1, mul_one, hneg]
      _ = ((-1) ^ S.card * ∏ k ∈ S, (k : ZMod M)) * ∏ k ∈ S, (k : ZMod M) := by ring
  exact hY.mul_right_cancel key

/-! ### Power sums of inverse squares of units (step 3 of Lemma A) -/

open Classical in
/-- `invSq x = x⁻²` on units of `ZMod q`, and `0` elsewhere. -/
noncomputable def invSq {q : ℕ} (x : ZMod q) : ZMod q := if IsUnit x then (x⁻¹) ^ 2 else 0

/-- If `2` is a unit of `ZMod q` then `3 * Σ_x invSq x = 0`: multiplying by `2` permutes
`ZMod q`, and `4 * invSq (2 x) = invSq x`. -/
theorem three_mul_sum_invSq {q : ℕ} [NeZero q] (h2 : IsUnit (2 : ZMod q)) :
    3 * ∑ x : ZMod q, invSq x = 0 := by
  obtain ⟨u, hu⟩ := h2
  have hperm : ∑ x : ZMod q, invSq (2 * x) = ∑ x : ZMod q, invSq x :=
    Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x => by rw [Units.mulLeft_apply, hu])
  have h2i : (2 : ZMod q) * 2⁻¹ = 1 := ZMod.mul_inv_of_unit _ (hu ▸ u.isUnit)
  have hpt : ∀ x : ZMod q, 4 * invSq (2 * x) = invSq x := by
    intro x
    unfold invSq
    by_cases hx : IsUnit x
    · have h2x : IsUnit (2 * x) := (hu ▸ u.isUnit : IsUnit (2 : ZMod q)).mul hx
      rw [ite_eq_left h2x, ite_eq_left hx]
      have hxi : x * x⁻¹ = 1 := ZMod.mul_inv_of_unit _ hx
      have e : (2 * x)⁻¹ = 2⁻¹ * x⁻¹ := ZMod.inv_eq_of_mul_eq_one _ _ _ (by
        linear_combination (x * x⁻¹) * h2i + hxi)
      rw [e]
      linear_combination (2 * 2⁻¹ + 1) * (x⁻¹) ^ 2 * h2i
    · have h2x : ¬ IsUnit (2 * x) := fun h => hx (isUnit_of_mul_isUnit_right h)
      rw [ite_eq_right h2x, ite_eq_right hx, mul_zero]
  have h4 : 4 * ∑ x : ZMod q, invSq x = ∑ x : ZMod q, invSq x := by
    conv_lhs => rw [← hperm]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => hpt x)
  linear_combination h4

theorem sum_range_eq_sum_zmod {q : ℕ} [NeZero q] (f : ZMod q → ZMod q) :
    ∑ k ∈ range q, f (k : ZMod q) = ∑ x : ZMod q, f x := by
  refine Finset.sum_nbij' (fun k => (k : ZMod q)) (fun x => x.val) (fun _ _ => mem_univ _)
    (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun k hk => ?_)
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  exact ZMod.val_cast_of_lt (mem_range.mp hk)

theorem sum_range_mul_periodic {q : ℕ} (f : ZMod q → ZMod q) (u : ℕ) :
    ∑ k ∈ range (q * u), f (k : ZMod q) = u • ∑ k ∈ range q, f (k : ZMod q) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    push_cast
    simp

open Classical in
theorem sum_K_eq {p a n : ℕ} (hp : p.Prime) (ha : 0 < a) (f : ZMod (p ^ a) → ZMod (p ^ a)) :
    ∑ k ∈ K p n, f (k : ZMod (p ^ a)) =
      ∑ k ∈ range n, (if IsUnit (k : ZMod (p ^ a)) then f k else 0) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_K, mem_filter, mem_range, ZMod.isUnit_natCast_iff_not_dvd_pow hp ha]
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (dvd_zero p) h3
    · exact hk

/-- Step 3 of Lemma A: for an odd prime `p` and `p ^ a ∣ n` (`a ≥ 1`),
`3 * Σ_{k ∈ K} k⁻² = 0` in `ZMod (p ^ a)`. -/
theorem three_mul_sum_K_invSq {p a n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hn : p ^ a ∣ n) :
    3 * ∑ k ∈ K p n, ((k : ZMod (p ^ a))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : IsUnit (2 : ZMod (p ^ a)) := by
    rw [show (2 : ZMod (p ^ a)) = ((2 : ℕ) : ZMod (p ^ a)) by norm_cast,
      ZMod.isUnit_natCast_iff_not_dvd_pow hp ha]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨u, rfl⟩ := hn
  rw [sum_K_eq hp ha (fun x => (x⁻¹) ^ 2)]
  change 3 * ∑ k ∈ range (p ^ a * u), invSq (k : ZMod (p ^ a)) = 0
  rw [sum_range_mul_periodic invSq u, sum_range_eq_sum_zmod invSq, mul_smul_comm,
    three_mul_sum_invSq h2, smul_zero]

/-- The `n² Σ k⁻² = 0` hypothesis of `prod_add_eq`, for an odd prime `p`, from step 3, given a
divisibility transfer `hdiv` (which encodes how much of `p` the modulus `M` asks for). -/
theorem sq_mul_sum_invSq_eq_zero {p a n M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hn : p ^ a ∣ n) (hqM : p ^ a ∣ M) [NeZero M]
    (hunit : ∀ k ∈ K p n, IsUnit (k : ZMod M))
    (hdiv : ∀ v : ℕ, p ^ a ∣ 3 * v → M ∣ n ^ 2 * v) :
    (n : ZMod M) ^ 2 * ∑ k ∈ K p n, ((k : ZMod M)⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set z := ∑ k ∈ K p n, ((k : ZMod M)⁻¹) ^ 2 with hz
  set φ := ZMod.castHom hqM (ZMod (p ^ a)) with hφ
  have hφinv : ∀ k ∈ K p n, φ ((k : ZMod M)⁻¹) = (k : ZMod (p ^ a))⁻¹ := by
    intro k hk
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← map_natCast φ k, ← map_mul, ZMod.mul_inv_of_unit _ (hunit k hk), map_one]
  have hφz : φ z = ∑ k ∈ K p n, ((k : ZMod (p ^ a))⁻¹) ^ 2 := by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl (fun k hk => by rw [map_pow, hφinv k hk])
  have h3 : ((3 * z.val : ℕ) : ZMod (p ^ a)) = 0 := by
    have h := three_mul_sum_K_invSq hp hp2 ha hn
    rw [← hφz, hφ, ZMod.castHom_apply, ZMod.cast_eq_val] at h
    push_cast
    exact h
  rw [ZMod.natCast_eq_zero_iff] at h3
  have hM := hdiv _ h3
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact hM

/-! ### The general split congruence and its three instances -/

/-- For a prime `p` and `m ≥ 1`, under the hypotheses of `prod_add_eq` for `K p (p m)`,
`w (p m) = (-1) ^ (p m - m) * w m` in `ZMod M`. -/
theorem w_zmod_split {p m M : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hcop : ∀ k, ¬ p ∣ k → IsUnit (k : ZMod M))
    (hn4 : ((p * m : ℕ) : ZMod M) ^ 4 = 0)
    (hsum : ((p * m : ℕ) : ZMod M) ^ 2 * ∑ k ∈ K p (p * m), ((k : ZMod M)⁻¹) ^ 2 = 0) :
    (w (p * m) : ZMod M) = (-1) ^ (p * m - m) * (w m : ZMod M) := by
  have hunit : ∀ k ∈ K p (p * m), IsUnit (k : ZMod M) := fun k hk => hcop k (mem_K.mp hk).2.2
  have hinv : ∀ k ∈ K p (p * m), k ≤ p * m ∧ p * m - k ∈ K p (p * m) := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := mem_K.mp hk
    refine ⟨h2.le, mem_K.mpr ⟨by omega, by omega, fun h => h3 ?_⟩⟩
    have hsum' : p ∣ (p * m - k) + k := by
      rw [Nat.sub_add_cancel h2.le]
      exact dvd_mul_right p m
    exact (Nat.dvd_add_right h).mp hsum'
  have hprod := prod_add_eq (K p (p * m)) hunit hinv hn4 hsum
  rw [card_K_mul hp.pos hm] at hprod
  have hsplit := congrArg (fun x : ℕ => (x : ZMod M)) (w_split hp.pos hm)
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] at hsplit
  push_cast at hprod
  have hY : IsUnit (∏ k ∈ K p (p * m), (k : ZMod M)) := IsUnit.prod_iff.mpr hunit
  apply hY.mul_right_cancel
  rw [hsplit, hprod]
  ring

/-- **Lemma A** (Jacobsthal's congruence at `(2m, m)`; known, re-derived elementarily).
For a prime `p ≥ 5`, `a ≥ 1` and `p ^ a ∣ n`: `w n ≡ w (n / p) [MOD p ^ (3 a)]`. -/
theorem lemmaA {p a n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 1 ≤ a) (hn : p ^ a ∣ n) :
    w n ≡ w (n / p) [MOD p ^ (3 * a)] := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · rw [Nat.zero_div]
  have hpn : p ∣ n := (dvd_pow_self p (by omega)).trans hn
  obtain ⟨m, rfl⟩ := hpn
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hnpos
    · exact h
  rw [Nat.mul_div_cancel_left m hp.pos]
  have : NeZero (p ^ (3 * a)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : ZMod (p ^ (3 * a))) := fun k hk =>
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hk
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  obtain ⟨u, hu⟩ := hn
  have hn4 : ((p * m : ℕ) : ZMod (p ^ (3 * a))) ^ 4 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hu]
    exact ⟨p ^ a * u ^ 4, by ring⟩
  have hdiv : ∀ v : ℕ, p ^ a ∣ 3 * v → p ^ (3 * a) ∣ (p * m) ^ 2 * v := by
    intro v hv
    have hcop3 : Nat.Coprime (p ^ a) 3 :=
      Nat.Coprime.pow_left a ((Nat.coprime_primes hp Nat.prime_three).mpr hp3)
    obtain ⟨c, hc⟩ := hcop3.dvd_of_dvd_mul_left hv
    rw [hu, hc]
    exact ⟨u ^ 2 * c, by ring⟩
  have hsum := sq_mul_sum_invSq_eq_zero hp hp2 (by omega) ⟨u, hu⟩
    (pow_dvd_pow p (by omega)) (fun k hk => hcop k (mem_K.mp hk).2.2) hdiv
  have h := w_zmod_split hp hm hcop hn4 hsum
  have heven : Even (p * m - m) := by
    rw [← Nat.sub_one_mul]
    exact (hp.even_sub_one hp2).mul_right m
  rw [heven.neg_one_pow, one_mul] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

/-- **Lemma A at `p = 3`** (Jacobsthal's exponent drops by one at `p = 3`).
For `a ≥ 1` and `3 ^ a ∣ n`: `w n ≡ w (n / 3) [MOD 3 ^ (3 a - 1)]`. -/
theorem lemmaA_three {a n : ℕ} (ha : 1 ≤ a) (hn : 3 ^ a ∣ n) :
    w n ≡ w (n / 3) [MOD 3 ^ (3 * a - 1)] := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · rw [Nat.zero_div]
  have hpn : 3 ∣ n := (dvd_pow_self 3 (by omega)).trans hn
  obtain ⟨m, rfl⟩ := hpn
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hnpos
    · exact h
  rw [Nat.mul_div_cancel_left m (by norm_num)]
  have : NeZero (3 ^ (3 * a - 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hcop : ∀ k : ℕ, ¬ 3 ∣ k → IsUnit (k : ZMod (3 ^ (3 * a - 1))) := fun k hk =>
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three (by omega)).mpr hk
  obtain ⟨u, hu⟩ := hn
  have hn4 : ((3 * m : ℕ) : ZMod (3 ^ (3 * a - 1))) ^ 4 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hu]
    refine ⟨3 ^ (a + 1) * u ^ 4, ?_⟩
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have hdiv : ∀ v : ℕ, 3 ^ a ∣ 3 * v → 3 ^ (3 * a - 1) ∣ (3 * m) ^ 2 * v := by
    intro v hv
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
    rw [pow_succ, mul_comm (3 ^ b) 3] at hv
    obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hv
    rw [hu, hc]
    refine ⟨u ^ 2 * c, ?_⟩
    rw [show 3 * (b + 1) - 1 = 3 * b + 2 by omega]
    ring
  have hsum := sq_mul_sum_invSq_eq_zero Nat.prime_three (by norm_num) (by omega) ⟨u, hu⟩
    (pow_dvd_pow 3 (by omega)) (fun k hk => hcop k (mem_K.mp hk).2.2) hdiv
  have h := w_zmod_split Nat.prime_three hm hcop hn4 hsum
  have heven : Even (3 * m - m) := ⟨m, by omega⟩
  rw [heven.neg_one_pow, one_mul] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

/-- **The `p = 2` step modulo 4:** `w (2 m) = (-1) ^ m * w m` in `ZMod 4` for `m ≥ 1`. -/
theorem w_two_mul_zmod_four {m : ℕ} (hm : 1 ≤ m) :
    (w (2 * m) : ZMod 4) = (-1) ^ m * (w m : ZMod 4) := by
  have hcop : ∀ k : ℕ, ¬ 2 ∣ k → IsUnit (k : ZMod 4) := by
    intro k hk
    rw [ZMod.isUnit_iff_coprime]
    have h : Nat.Coprime k (2 ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
        Nat.prime_two).mpr hk))
    simpa using h
  have hsq : ((2 * m : ℕ) : ZMod 4) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨m ^ 2, by ring⟩
  have hn4 : ((2 * m : ℕ) : ZMod 4) ^ 4 = 0 := by
    calc ((2 * m : ℕ) : ZMod 4) ^ 4 = (((2 * m : ℕ) : ZMod 4) ^ 2) ^ 2 := by ring
      _ = 0 := by rw [hsq, zero_pow two_ne_zero]
  have hsum : ((2 * m : ℕ) : ZMod 4) ^ 2 * ∑ k ∈ K 2 (2 * m), ((k : ZMod 4)⁻¹) ^ 2 = 0 := by
    rw [hsq, zero_mul]
  have h := w_zmod_split Nat.prime_two hm hcop hn4 hsum
  rwa [show 2 * m - m = m by omega] at h

end WolstenholmeConversePrimePowers
