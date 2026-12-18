module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Tactic

/-! A constructive lift through the principal units. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Local

variable {p a u y : ℕ}

theorem generator_step (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : u ≡ 1 + p [MOD p^2]) (e : ℕ) :
    u^(p^e) ≡ 1 + p^(e+1) [MOD p^(e+2)] := by
  have hl : 1 + p ≤ u := by
    have h : 1 + p < p^2 := by nlinarith
    have h' := Nat.mod_le u (p^2)
    unfold Nat.ModEq at hu
    rwa [hu, Nat.mod_eq_of_lt h] at h'
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hl).mp hu.symm
  have heq : u = 1 + p * (1+p*z) := by
    rw [show 1 + p * (1+p*z) = 1+p+p^2*z by ring, ← hz, Nat.add_sub_of_le hl]
  obtain ⟨j,hj⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ) (u := p) (v := p)
    hp (dvd_refl p) (by rw [Nat.cast_id, ← pow_two, ← pow_succ]; exact pow_dvd_pow _ hp3) (1+p*z) e
  rw [heq, hj, Nat.cast_id, show 1+p^e*p*(1+p*z+p*j) =
    (1+p^(e+1))+p^(e+2)*(z+j) by ring]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

theorem linear_step (p e j : ℕ) :
    (1+p^(e+1))^j ≡ 1+p^(e+1)*j [MOD p^(e+2)] := by
  induction j with
  | zero => simp [Nat.ModEq.refl]
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [show (1+p^(e+1)*j)*(1+p^(e+1)) = (1+p^(e+1)*(j+1))+p^(e+2)*(p^e*j) by ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

theorem correct (hp : p.Prime) (e : ℕ) (ha : a ≡ 1 [MOD p])
    (h : a ≡ y [MOD p^(e+1)]) :
    ∃ j : ℕ, a * (1 + p^(e+1)) ^ j ≡ y [MOD p^(e+2)] := by
  rw [Nat.modEq_iff_dvd] at h ha
  push_cast at h ha
  obtain ⟨z,hz⟩ := h
  obtain ⟨v,hv⟩ := ha
  let j := (z % (p:ℤ)).toNat
  have hj : (j:ℤ) = z % (p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
  have hzj : z - j = (p:ℤ) * (z / (p:ℤ)) := by
    rw [hj]
    linear_combination -(Int.emod_add_mul_ediv z (p:ℤ))
  refine ⟨j, ((linear_step p e j).mul_left a).trans ?_⟩
  rw [Nat.modEq_iff_dvd]
  push_cast
  refine ⟨z / (p:ℤ) + v*j, ?_⟩
  linear_combination hz + (p:ℤ)^(e+1)*hzj + (p:ℤ)^(e+1)*j*hv

theorem reach (hp : p.Prime) (hp3 : 3 ≤ p) (ha : a ≡ 1 [MOD p])
    (hu : u ≡ 1 + p [MOD p^2]) (hy : y ≡ 1 [MOD p]) (e : ℕ) :
    ∃ t : ℕ, a * u^t ≡ y [MOD p^(e+1)] := by
  induction e with
  | zero => exact ⟨0, by rw [pow_zero, mul_one, pow_one]; exact ha.trans hy.symm⟩
  | succ e ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨j,hj⟩ := correct hp e
      ((ht.of_dvd (dvd_pow_self p (Nat.succ_ne_zero e))).trans hy) ht
    refine ⟨t+p^e*j, ?_⟩
    rw [pow_add u, pow_mul u, ← mul_assoc]
    exact (((generator_step hp hp3 hu e).pow j).mul_left _).trans hj

end WolstenholmeConversePrimePowers.Extension.Local
