module

public import Extension.Principal

/-! Lift a unit by one digit, with a correction exponent in the range [0, p). -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Weight

theorem correct_digit {p a y j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (ha : ¬ p ∣ a)
    (h : a ≡ y [MOD p^j]) :
    ∃ c : ℕ, c < p ∧ a * (1+p^j)^c ≡ y [MOD p^(j+1)] := by
  cases j with
  | zero => omega
  | succ e =>
    rw [Nat.modEq_iff_dvd] at h
    push_cast at h
    obtain ⟨z, hz⟩ := h
    -- The missing digit z can be negative, so solve a*c ≡ z over the integers.
    obtain ⟨u, hu⟩ := Int.mod_coprime (hp.coprime_iff_not_dvd.mpr ha).symm
    obtain ⟨c, hcp, hc⟩ := Int.existsUnique_equiv_nat (u*z)
      (show (0 : ℤ) < p by exact_mod_cast hp.pos)
    have hac : (a : ℤ) * c ≡ z [ZMOD p] := by
      refine (hc.mul_left (a : ℤ)).trans ?_
      rw [← mul_assoc]
      simpa only [one_mul] using hu.mul_right z
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hac
    refine ⟨c, by exact_mod_cast hcp, ((Local.linear_step p e c).mul_left a).trans ?_⟩
    rw [Nat.modEq_iff_dvd]
    push_cast
    refine ⟨t, ?_⟩
    linear_combination hz + (p : ℤ)^(e+1) * ht

end WolstenholmeConversePrimePowers.Extension.Weight

#print axioms WolstenholmeConversePrimePowers.Extension.Weight.correct_digit
