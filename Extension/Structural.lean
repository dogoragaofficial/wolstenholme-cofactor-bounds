module

public import Extension.StructuralLift
public import Extension.StructuralEndpoint
public import Extension.StructuralTernary

/-!
Structural obstructions for the converse of Wolstenholme's theorem.

* StructuralBlocks and StructuralGap prove the separated-block congruences.
* StructuralLift constructs arbitrary local targets and exact failures at 3.
* StructuralEndpoint proves the signed reflection around prime-power midpoints.
* StructuralTernary proves the mod-9 adjacency criterion and three-one exclusion.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

open Nat

/-- For every odd prime the e−1 zeros in the gap theorem cannot in general be
reduced to e−2. Here the precision is e+1 and the gap has just e−1 zeros. -/
theorem centralBinom_gap_sharp {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ centralBinom (p ^ e + 1) ≡ centralBinom (p ^ e) * centralBinom 1 [MOD p ^ (e + 1)] := by
  intro h
  have ht := h.mul_left (p ^ e + 1)
  rw [Nat.succ_mul_centralBinom_succ, show centralBinom 1 = 2 by decide,
    show 2 * (2 * p ^ e + 1) * centralBinom (p ^ e) =
      (p ^ e + 1) * (centralBinom (p ^ e) * 2) + p ^ e * (2 * centralBinom (p ^ e)) by ring] at ht
  have hd := Nat.add_modEq_left_iff.mp ht
  rw [pow_succ] at hd
  have hd' := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) hd
  have hb : centralBinom (p ^ e) ≡ 2 [MOD p] := by
    simpa only [one_mul, pow_zero, pow_one, show centralBinom 1 = 2 by decide] using
      centralBinom_truncate hp hp3 (d := 0) (k := e) (e := 1) (by omega)
        (by split <;> omega) 1
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact (hp.dvd_mul.mp hd').elim h2 (fun hc => h2 ((hb.dvd_iff dvd_rfl).mp hc))

/-- The two possible positions of digits 1 and 2, separated by at least one
zero, admit no C₂ or C₃ solutions. A C₁ solution requires p = 5 and k = 1. -/
theorem passesC_digits_one_two {p a b k g r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) (hg : 2 ≤ g) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (hc : PassesC ((a * p ^ g + b) * p ^ k) r) :
    p = 5 ∧ k = 1 ∧ r = 1 := by
  have hb : b < p ^ (0 + 1) := by rw [pow_one]; omega
  have hm : 0 < a * p ^ g + b := by omega
  have hv : centralBinom a * centralBinom b = 12 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htest (e : ℕ) (he : e ≤ 2) (hkr : e ≤ k * r) : p ^ e ∣ 10 := by
    have ht := passesC_two_blocks hp hp3 (d := 0) (e := e) (by omega)
      (by split <;> omega) hb (by omega) hkr hm hc
    rw [pow_zero, mul_one, mul_one, hv] at ht
    exact ht.symm.dvd'
  have h1 := htest 1 (by omega) (Nat.mul_pos hk hr)
  rw [pow_one, show 10 = 2 * 5 by decide] at h1
  have h5 := (hp.dvd_mul.mp h1).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have heq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
  subst p
  have hlt : k * r < 2 := by
    by_contra! hge
    exact absurd (htest 2 le_rfl hge) (by decide)
  have := Nat.le_mul_of_pos_left r hk
  have := Nat.le_mul_of_pos_right k hr
  omega

private theorem copies_parity (g j : ℕ) : spacedCopies 3 g 1 j ≡ j [MOD 2] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [spacedCopies]
    have h := (show 3 ≡ 1 [MOD 2] by decide).pow g
    rw [one_pow] at h
    simpa only [mul_one] using (ih.mul h).add_right 1

/-- An unbounded collection of odd composites for each prescribed local target.
The order k of 3 is exact. -/
theorem unbounded_ternary_targets {k y : ℕ} (hk : 1 ≤ k) (hy : y ≡ 1 [MOD 3]) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Odd n ∧ ¬ n.Prime ∧ 3 ^ k ∣ n ∧ ¬ 3 ^ (k + 1) ∣ n ∧
      w n ≡ y [MOD 3 ^ (3 * k)] := by
  obtain ⟨t, ht⟩ := sparse_ternary_full_local hk hy
  let g := N + 3 * k
  let m := spacedCopies 3 g 1 (2 * t + 3)
  obtain ⟨hu, hw⟩ := ht g (by unfold g; omega)
  have hg : g < 3 ^ g :=
    lt_of_lt_of_le (show g < 2 ^ g from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) g)
  have hm : g < m := by
    have hpos : 0 < spacedCopies 3 g 1 (2 * t + 2) := by
      rw [spacedCopies]
      omega
    have hle := Nat.le_mul_of_pos_left (3 ^ g) hpos
    unfold m
    rw [spacedCopies]
    omega
  have hn := lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m (by positivity : 0 < 3 ^ k))
  have hg3 : 3 ≤ g := by unfold g; omega
  have hgN : N ≤ g := by unfold g; omega
  have hdiv : 3 ^ k ∣ m * 3 ^ k := dvd_mul_left _ _
  refine ⟨m * 3 ^ k, by omega, ?_, ?_, hdiv, ?_, hw⟩
  · have hmod := (copies_parity g (2 * t + 3)).mul ((show 3 ≡ 1 [MOD 2] by decide).pow k)
    rw [one_pow, mul_one] at hmod
    apply Nat.not_even_iff_odd.mp
    intro he
    have hbad := (hmod.dvd_iff (dvd_refl 2)).mp (even_iff_two_dvd.mp he)
    omega
  · exact Nat.not_prime_of_dvd_of_ne ((dvd_pow_self 3 (by omega : k ≠ 0)).trans hdiv)
      (by decide) (by omega)
  · intro h
    rw [pow_succ, mul_comm m] at h
    exact (by decide : ¬ 3 ∣ 1) ((hu.dvd_iff dvd_rfl).mp
      (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3 ^ k) h))

/-- The first local failure can be the last required digit of C₃, for
arbitrarily large odd composites with any fixed exact order k at 3. -/
theorem unbounded_ternary_last_digit {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Odd n ∧ ¬ n.Prime ∧ 3 ^ k ∣ n ∧ ¬ 3 ^ (k + 1) ∣ n ∧
      w n ≡ 1 [MOD 3 ^ (3 * k - 1)] ∧ ¬ w n ≡ 1 [MOD 3 ^ (3 * k)] ∧ ¬ PassesC n 3 := by
  have hy : 1 + 3 ^ (3 * k - 1) ≡ 1 [MOD 3] :=
    Nat.add_modEq_left_iff.mpr (dvd_pow_self _ (by omega))
  obtain ⟨n, hn, ho, hc, hd, he, hw⟩ := unbounded_ternary_targets hk hy N
  have hf : ¬ w n ≡ 1 [MOD 3 ^ (3 * k)] := by
    intro h
    have hbad := Nat.add_modEq_left_iff.mp (hw.symm.trans h)
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ (by decide : 1 < (3 : ℕ))
      (show 3 * k - 1 < 3 * k by omega))) hbad
  refine ⟨n, hn, ho, hc, hd, he, (hw.of_dvd (pow_dvd_pow 3 (by omega : 3 * k - 1 ≤ 3 * k))).trans
    (Nat.add_modEq_left_iff.mpr dvd_rfl), hf, ?_⟩
  intro hpass
  apply hf
  apply Nat.ModEq.of_dvd _ hpass
  rw [mul_comm 3 k, pow_mul]
  exact pow_dvd_pow_of_dvd hd 3

#print axioms unbounded_ternary_targets
#print axioms unbounded_ternary_last_digit
#print axioms centralBinom_gap_sharp
#print axioms passesC_digits_one_two
#print axioms centralBinom_blocks
#print axioms passesC_two_blocks
#print axioms five_cube_residue
#print axioms not_passesC_five_cube
#print axioms sparse_ternary_exact_failure
#print axioms sparse_ternary_full_local
#print axioms sparse_ternary_last_digit
#print axioms endpoint_obstruction_all
#print axioms endpoint_dvd_all
#print axioms not_passesC_endpoint_zero
#print axioms not_passesC_endpoint_one
#print axioms w_mod_nine_iff_digits
#print axioms not_passesC_of_ternary_count_three

end WolstenholmeConversePrimePowers.Extension
