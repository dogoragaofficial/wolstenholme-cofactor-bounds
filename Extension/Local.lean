module

public import Extension.Words

/-! No finite local precision test at an odd base prime suffices by itself. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Local

open Nat
variable {p k y e : ℕ}

/-- The shift k can be held fixed while prescribing an arbitrarily high precision.
The number of blocks is fixed once the target is chosen. Every larger gap works. -/
theorem prescribe (hp : p.Prime) (hp3 : 3 ≤ p) (hy : y ≡ 1 [MOD p]) (k e : ℕ) :
    ∃ t : ℕ, ∀ g : ℕ, 1+(e+1) ≤ g →
      let m := word p g t
      p^g < m ∧ m ≡ 1 [MOD p] ∧ Odd m ∧ w (m*p^k) ≡ y [MOD p^(e+1)] := by
  have ha : w (1*p^k) ≡ 1 [MOD p] := by
    simpa only [pow_zero,mul_one,w_one,pow_one] using
      w_truncate hp hp3 (d:=0) (k:=k) (e:=1) (by omega) (by split <;> omega) 1
  have hu := generator hp hp3 (e+1)
  have hg1 : G p (e+1) ≡ 1 [MOD p] :=
    (hu.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (Nat.add_modEq_left_iff.mpr dvd_rfl)
  have hb := ha.mul hg1
  rw [mul_one (1:ℕ)] at hb
  obtain ⟨t, ht⟩ := reach hp hp3 hb hu hy e
  refine ⟨t, fun g hg => ?_⟩
  obtain ⟨h1,h2,h3⟩ := word_properties hp hp3 (by omega : 1 ≤ g) t
  refine ⟨h1,h2,h3,(word_product hp hp3 hg k t).trans ?_⟩
  rwa [pow_succ' (G p (e+1)),← mul_assoc]

theorem unbounded (hp : p.Prime) (hp3 : 3 ≤ p) (hy : y ≡ 1 [MOD p]) (k e L : ℕ) :
    ∃ m : ℕ, L < m ∧ ¬ p ∣ m ∧ Odd m ∧ w (m*p^k) ≡ y [MOD p^e] := by
  obtain ⟨t, ht⟩ := prescribe hp hp3 hy k e
  obtain ⟨hm,hmp,ho,hw⟩ := ht (L+e+2) (by omega)
  have hl : L < p^(L+e+2) := (Nat.lt_two_pow_self (n:=L)).trans_le
    ((Nat.pow_le_pow_left hp.two_le L).trans (Nat.pow_le_pow_right hp.pos (by omega)))
  exact ⟨_, hl.trans hm, fun hd => hp.not_dvd_one ((hmp.dvd_iff dvd_rfl).mp hd),
    ho, hw.of_dvd (pow_dvd_pow _ (by omega))⟩

/-- At every odd prime, the first failure may lie at the very last digit required. -/
theorem last_digit (hp : p.Prime) (hp3 : 3 ≤ p) {r : ℕ} (hkr : 2 ≤ k*r) (L : ℕ) :
    ∃ m : ℕ, L < m ∧ ¬ p ∣ m ∧ Odd m ∧
      w (m*p^k) ≡ 1 [MOD p^(k*r-1)] ∧ ¬ w (m*p^k) ≡ 1 [MOD p^(k*r)] ∧
      ¬ PassesC (m*p^k) r := by
  have hy : 1 + p^(k*r-1) ≡ 1 [MOD p] := Nat.add_modEq_left_iff.mpr (dvd_pow_self _ (by omega))
  obtain ⟨m, hm, hu, ho, hw⟩ := unbounded hp hp3 hy k (k*r) L
  have hf : ¬ w (m*p^k) ≡ 1 [MOD p^(k*r)] := by
    intro ht
    have hd := Nat.add_modEq_left_iff.mp (hw.symm.trans ht)
    exact (Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _)
      (pow_lt_pow_right₀ hp.one_lt (by omega : k*r-1 < k*r))) hd
  refine ⟨m, hm, hu, ho, (hw.of_dvd (pow_dvd_pow p (by omega : k*r-1 ≤ k*r))).trans
    (Nat.add_modEq_left_iff.mpr dvd_rfl), hf, fun h => hf (h.of_dvd ?_)⟩
  rw [mul_pow,← pow_mul]
  exact dvd_mul_left _ _

#print axioms prescribe
#print axioms unbounded
#print axioms last_digit
end WolstenholmeConversePrimePowers.Extension.Local
