/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.PrimePowers
public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Lemma B, Lemma B′ and the reduction of the families `n = m p ^ k`

* `prime_dvd_w_of_lt_of_le`: an odd prime `p` with `m < p ≤ 2 m` divides `w m`.
* `lemmaB`: for `p ≥ 5` prime and `r ≤ 3`, `w (m p) ≡ 1 [MOD p ^ r] ↔ p ^ r ∣ w m - 1`;
  `lemmaB_bounds`: then `2 m < p` and `p ^ r ≤ w m - 1` (for `m ≥ 2`, `m < p`, `r ≥ 1`).
* `pow_min_dvd_of_passesC` (Lemma C's corollary, all `k ≥ 1`):
  `PassesC (m p ^ k) r → p ^ min (r k) 3 ∣ w m - 1`.
* `familyT2_C23_of_noSq` / `familyT2prime_C1_of_noSq`: for `m ≥ 2` with `NoLargeSqFactor m`
  (no prime `p > 2 m` has `p ^ 2 ∣ w m - 1`), no `n = m p ^ k` (`p > m` prime, `k ≥ 1`)
  passes `(C_2)` or `(C_3)`, and none with `k ≥ 2` passes `(C_1)` (Lemma B′ / Corollary T2′).
* `passesC_one_mul_prime_iff`: for `p > m ≥ 1`, `p ≥ 5`, `m p` passes `(C_1)` iff
  `p ∣ w m - 1` and `w (m p) ≡ 1 [MOD m]`.

Note on the brief's wording: chaining Lemma A along `m p ^ k, m p ^ (k-1), …, m` gives the
modulus `p ^ 3` at the last step, so the correct exponent is `min (r k) 3`, not `r k`
(`w 25 ≢ w 1 (mod 5 ^ 6)` since `w 25 ≡ w 5 = 126`).
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-- An odd prime `p` with `m < p ≤ 2 m` divides `w m` (it divides `C(2m, m) = 2 w m`). -/
theorem prime_dvd_w_of_lt_of_le {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmp : m < p)
    (hp2m : p ≤ 2 * m) : p ∣ w m := by
  have hm : 1 ≤ m := by omega
  have hc : p ∣ Nat.choose (m + m) m := Nat.Prime.dvd_choose_add hp hmp hmp (by omega)
  have h2 : p ∣ 2 * w m := by
    rw [two_mul_w hm, Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact hc
  rcases (Nat.Prime.dvd_mul hp).mp h2 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
  · exact h

/-- If an odd prime `p > m` divides `w m - 1` then `p > 2 m`. -/
theorem two_mul_lt_of_dvd_w_sub_one {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmp : m < p)
    (hd : p ∣ w m - 1) : 2 * m < p := by
  by_contra hle
  have h1 := prime_dvd_w_of_lt_of_le hp hp2 hmp (by omega)
  have hw := w_pos m
  have h3 : p ∣ w m - (w m - 1) := Nat.dvd_sub h1 hd
  rw [show w m - (w m - 1) = 1 by omega] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem modEq_one_iff_dvd_sub_one {q x : ℕ} (hx : 1 ≤ x) : x ≡ 1 [MOD q] ↔ q ∣ x - 1 :=
  ⟨fun h => (Nat.modEq_iff_dvd' hx).mp h.symm, fun h => ((Nat.modEq_iff_dvd' hx).mpr h).symm⟩

/-- **Lemma B** (congruence part): for a prime `p ≥ 5` and `r ≤ 3`,
`w (m p) ≡ 1 [MOD p ^ r] ↔ p ^ r ∣ w m - 1`. -/
theorem lemmaB {p m r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : r ≤ 3) :
    w (m * p) ≡ 1 [MOD p ^ r] ↔ p ^ r ∣ w m - 1 := by
  have h : w (m * p) ≡ w m [MOD p ^ r] := by
    have := w_mul_pow_modEq_cube hp hp5 m 1
    rw [pow_one] at this
    exact this.of_dvd (pow_dvd_pow p hr)
  rw [← modEq_one_iff_dvd_sub_one (w_pos m)]
  exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

/-- **Lemma B** (bounds): for `p ≥ 5` prime, `2 ≤ m < p`, `r ≥ 1` and `p ^ r ∣ w m - 1`:
`2 m < p` and `p ^ r ≤ w m - 1`. -/
theorem lemmaB_bounds {p m r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m) (hmp : m < p)
    (hr : 1 ≤ r) (hd : p ^ r ∣ w m - 1) : 2 * m < p ∧ p ^ r ≤ w m - 1 := by
  refine ⟨two_mul_lt_of_dvd_w_sub_one hp (by omega) hmp
    ((dvd_pow_self p (by omega)).trans hd), Nat.le_of_dvd ?_ hd⟩
  have := three_le_w hm
  omega

/-- **Lemma C**, consequence: if `m p ^ k` passes `(C_r)` (`p ≥ 5` prime) then
`p ^ min (r k) 3 ∣ w m - 1`. -/
theorem pow_min_dvd_of_passesC {p m k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : PassesC (m * p ^ k) r) : p ^ min (r * k) 3 ∣ w m - 1 := by
  unfold PassesC at h
  have hdvd : p ^ min (r * k) 3 ∣ (m * p ^ k) ^ r := by
    rw [mul_pow, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow p ((min_le_left _ _).trans (by rw [mul_comm]))) _
  have h1 : w (m * p ^ k) ≡ 1 [MOD p ^ min (r * k) 3] := h.of_dvd hdvd
  have h2 : w (m * p ^ k) ≡ w m [MOD p ^ min (r * k) 3] :=
    (w_mul_pow_modEq_cube hp hp5 m k).of_dvd (pow_dvd_pow p (min_le_right _ _))
  exact (modEq_one_iff_dvd_sub_one (w_pos m)).mp (h2.symm.trans h1)

/-- **Lemma B′** (`k ≥ 2`): for `p ≥ 5` prime with `m < p`, if `m p ^ k` passes `(C_1)` then
`p ^ 2 ∣ w m - 1` and `2 m < p`. -/
theorem lemmaB_prime {p m k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmp : m < p) (hk : 2 ≤ k)
    (h : PassesC (m * p ^ k) 1) : p ^ 2 ∣ w m - 1 ∧ 2 * m < p := by
  have h1 := pow_min_dvd_of_passesC hp hp5 h
  have h2 : p ^ 2 ∣ w m - 1 := (pow_dvd_pow p (by omega)).trans h1
  exact ⟨h2, two_mul_lt_of_dvd_w_sub_one hp (by omega) hmp
    ((dvd_pow_self p (by norm_num)).trans h2)⟩

/-- No prime `p > 2 m` has `p ^ 2 ∣ w m - 1`: the per-`m` hypothesis of target T2. -/
def NoLargeSqFactor (m : ℕ) : Prop := ∀ p, p.Prime → 2 * m < p → ¬ p ^ 2 ∣ w m - 1

/-- For even `m ≥ 1`, an odd prime `p` and `k ≥ 1`, `n = m p ^ k` is even but not a power of
`2`, so `w n` is even and `n` fails `(C_1)`. -/
theorem not_passesC_one_of_even_mul {m p k : ℕ} (hm : 1 ≤ m) (hme : Even m) (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) : ¬ PassesC (m * p ^ k) 1 := by
  obtain ⟨j, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp only [pow_zero, one_mul] at hme
      exact absurd hme (Nat.not_even_iff_odd.mpr ho)
    · exact h
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hodd : Odd (o * p ^ k) := ho.mul (hpodd.pow)
  have h3 : 3 ≤ o * p ^ k := by
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have : 1 ≤ o := ho.pos
    nlinarith
  rw [mul_assoc]
  exact not_passesC_one_two_pow_mul hodd h3 hj

/-- **Target T2 for one cofactor** (with `NoLargeSqFactor m`): for every prime `p > m` and
every `k ≥ 1`, `n = m p ^ k` fails `(C_2)` and `(C_3)`. -/
theorem familyT2_C23_of_noSq {m : ℕ} (hm : 2 ≤ m) (hsq : NoLargeSqFactor m) {p k : ℕ}
    (hp : p.Prime) (hmp : m < p) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 2 ∧ ¬ PassesC (m * p ^ k) 3 := by
  by_cases hp5 : 5 ≤ p
  · have key : ∀ r, 2 ≤ r → ¬ PassesC (m * p ^ k) r := by
      intro r hr h
      have h1 := pow_min_dvd_of_passesC hp hp5 h
      have h2 : p ^ 2 ∣ w m - 1 := (pow_dvd_pow p (by
        rcases Nat.lt_or_ge (r * k) 3 with h3 | h3
        · rw [min_eq_left h3.le]; nlinarith
        · rw [min_eq_right h3]; omega)).trans h1
      exact hsq p hp (two_mul_lt_of_dvd_w_sub_one hp (by omega) hmp
        ((dvd_pow_self p (by norm_num)).trans h2)) h2
    exact ⟨key 2 le_rfl, key 3 (by norm_num)⟩
  · -- `p ∈ {3}` since `2 ≤ m < p < 5`; then `m = 2` and `n` is even.
    have hp3 : p = 3 := by
      have := hp.two_le
      have hp5' : p < 5 := by omega
      interval_cases p <;> first | rfl | omega | exact absurd hp (by decide)
    subst hp3
    have hm2 : m = 2 := by omega
    subst hm2
    have heven : 2 ∣ 2 * 3 ^ k := dvd_mul_right 2 _
    have hge : 2 ≤ 2 * 3 ^ k := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact ⟨not_passesC_of_even heven hge le_rfl, not_passesC_of_even heven hge (by norm_num)⟩

/-- **Corollary T2′ for one cofactor** (with `NoLargeSqFactor m`): for every prime `p > m`
and every `k ≥ 2`, `n = m p ^ k` fails `(C_1)`. -/
theorem familyT2prime_C1_of_noSq {m : ℕ} (hm : 2 ≤ m) (hsq : NoLargeSqFactor m) {p k : ℕ}
    (hp : p.Prime) (hmp : m < p) (hk : 2 ≤ k) : ¬ PassesC (m * p ^ k) 1 := by
  by_cases hp5 : 5 ≤ p
  · intro h
    obtain ⟨h2, hlt⟩ := lemmaB_prime hp hp5 hmp hk h
    exact hsq p hp hlt h2
  · have hp3 : p = 3 := by
      have := hp.two_le
      have hp5' : p < 5 := by omega
      interval_cases p <;> first | rfl | omega | exact absurd hp (by decide)
    subst hp3
    have hm2 : m = 2 := by omega
    subst hm2
    exact not_passesC_one_of_even_mul (by norm_num) even_two Nat.prime_three (by norm_num)
      (by omega)

/-- `(C_1)` for `n = m p` with `p > m ≥ 1` and `p ≥ 5` prime splits into the `p`-part
(Lemma B) and the `m`-part. -/
theorem passesC_one_mul_prime_iff {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmp : m < p) :
    PassesC (m * p) 1 ↔ p ∣ w m - 1 ∧ w (m * p) ≡ 1 [MOD m] := by
  have hcop : Nat.Coprime m p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)))
  unfold PassesC
  rw [pow_one, ← (Nat.modEq_and_modEq_iff_modEq_mul hcop)]
  have hB := lemmaB (m := m) hp hp5 (r := 1) (by norm_num)
  rw [pow_one] at hB
  rw [hB]
  exact And.comm

end WolstenholmeConversePrimePowers
