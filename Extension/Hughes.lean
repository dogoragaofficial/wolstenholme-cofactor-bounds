/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.SmallPrimeFamilies
public import WolstenholmeConversePrimePowers.T2Cert
public import Mathlib.Data.Nat.Factorization.Basic

/- Modified for this study. Extracted only the cofactor proofs from External.lean,
omitting the separate conditional prime-power corollary and its imports. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers

theorem passesC_mono {n r s : ℕ} (hrs : r ≤ s) (h : PassesC n s) : PassesC n r := by
  unfold PassesC at *
  exact h.of_dvd (pow_dvd_pow n hrs)

/-! ### Target T2 -/

/-- **T2 and T2′**: for `2 ≤ m ≤ 140`, every prime `p > m` and every `k ≥ 1`, `m p ^ k`
passes `(C_1)` iff `m p ^ k = 27173 = 29 · 937`, and fails `(C_2)` and `(C_3)`. -/
theorem familyT2 {m p k : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hp : p.Prime) (hmp : m < p)
    (hk : 1 ≤ k) :
    (PassesC (m * p ^ k) 1 ↔ m * p ^ k = 27173) ∧ ¬ PassesC (m * p ^ k) 2 ∧
      ¬ PassesC (m * p ^ k) 3 := by
  have hsq := noLargeSqFactor_le_140 h2 h140
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; exact passesC_27173⟩,
    familyT2_C23_of_noSq h2 hsq hp hmp hk⟩
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    by_cases hp5 : 5 ≤ p
    · rw [pow_one] at h ⊢
      obtain ⟨hd, hmod⟩ := (passesC_one_mul_prime_iff (by omega) hp hp5 hmp).mp h
      have hlt := two_mul_lt_of_dvd_w_sub_one hp (by omega) hmp hd
      obtain ⟨rfl, rfl⟩ := step5_le_140 h2 h140 hp hlt hd hmod
      norm_num
    · have hp3 : p = 3 := by
        have := hp.two_le
        have hp5' : p < 5 := by omega
        interval_cases p <;> first | rfl | omega | exact absurd hp (by norm_num)
      subst hp3
      have hm2 : m = 2 := by omega
      subst hm2
      exact absurd h (not_passesC_one_of_even_mul (by norm_num) even_two Nat.prime_three
        (by norm_num) le_rfl)
  · exact absurd h (familyT2prime_C1_of_noSq h2 hsq hp hmp hk2)

/-! ### The statement over every prime -/

/-- **Every `n` with a prime factor `p` whose cofactor `n / p ^ v_p(n)` lies in `[2, 140]`:**
`n` passes `(C_1)` iff `n = 27173`, and `n` fails `(C_2)` and `(C_3)`. (T2 and T2′ for
`p > m`, T2″ for `5 ≤ p < m`, T2‴ for `p = 3` and the parity argument for `p = 2`.) -/
theorem cofactor_le_140 {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p) (h140 : n / p ^ n.factorization p ≤ 140) :
    (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3 := by
  set k := n.factorization p with hk
  set m := n / p ^ k with hm
  have hn0 : n ≠ 0 := by
    intro h0
    rw [hm, h0, Nat.zero_div] at h2
    omega
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact hp.factorization_pos_of_dvd hn0 hpn
  have hnm : n = m * p ^ k := by
    rw [hm, hk, mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hpm : ¬ p ∣ m := by
    rw [hm, hk]
    exact Nat.not_dvd_ordCompl hp hn0
  have key : PassesC n 1 → n = 27173 := by
    intro h
    rw [hnm] at h ⊢
    by_cases hp2 : p = 2
    · subst hp2
      have hodd : Odd m := Nat.odd_iff.mpr (by omega)
      have hm3 : 3 ≤ m := by
        rcases hodd with ⟨c, hc⟩
        omega
      exact absurd h (familyTwo hm3 hodd hk1)
    by_cases hp3 : p = 3
    · subst hp3
      exact absurd h (familyT2ppp h2 h140 hpm hk1)
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 5 with h' | h'
      · interval_cases p <;> first | omega | exact absurd hp (by norm_num)
      · exact h'
    rcases Nat.lt_or_ge p m with hlt | hge
    · exact absurd h (familyT2pp h2 h140 hp hp5 hlt hpm hk1)
    · have hmp : m < p := by
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · exact absurd (dvd_of_eq heq.symm) hpm
        · exact hgt
      exact ((familyT2 h2 h140 hp hmp hk1).1).mp h
  refine ⟨⟨key, fun h => by rw [h]; exact passesC_27173⟩, fun h => ?_, fun h => ?_⟩
  · have := key (passesC_one_of_passesC (by norm_num) h)
    subst this
    exact not_passesC_27173_two h
  · have := key (passesC_one_of_passesC (by norm_num) h)
    subst this
    exact not_passesC_27173_two (passesC_mono (by norm_num) h)

end WolstenholmeConversePrimePowers
