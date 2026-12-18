module

public import Extension.StructuralLift
public import Extension.Principal
public import WolstenholmeConversePrimePowers.Kernel

/-!
Separated copies without an initial shift. The lowest block has no zero padding
below it. Each later copy contributes the same stabilized, shifted multiplier.
The rows at 82 and 3126 distinguish this from taking the unshifted power.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

open Nat

/-- Keep an arbitrary low block b and append u separated copies of a.
There is no restriction on carries inside either block. -/
theorem centralBinom_append_copies {p e d g a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a < p ^ d) (hb : b < p ^ d) (hg : e + d ≤ g) (u : ℕ) :
    centralBinom (spacedCopies p g a u * p ^ g + b) ≡
      centralBinom b * centralBinom (a * p ^ e) ^ u [MOD p ^ e] := by
  have hw : p ^ d ≤ p ^ (d + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ d)
  have hd : p ^ (d + e) ∣ spacedCopies p g a u * p ^ g :=
    (pow_dvd_pow p (by omega : d + e ≤ g)).mul_left _
  refine (centralBinom_blocks hp hd (hb.trans_le hw)).trans ?_
  rw [mul_comm (centralBinom b)]
  exact (centralBinom_copies hp hp3 (d := e) (by omega) (by split <;> omega)
    (ha.trans_le hw) (by omega) u).mul_right _

/-- With u+1 identical blocks only the first multiplier is unshifted. -/
theorem centralBinom_unshifted_copies {p e d g a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a < p ^ d) (hg : e + d ≤ g) (u : ℕ) :
    centralBinom (spacedCopies p g a (u + 1)) ≡
      centralBinom a * centralBinom (a * p ^ e) ^ u [MOD p ^ e] := by
  rw [spacedCopies]
  exact centralBinom_append_copies hp hp3 ha ha hg u

/-- Shifting a block preserves its value at square precision. -/
theorem centralBinom_shift_square {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (e a : ℕ) :
    centralBinom (a * p ^ e) ≡ centralBinom a [MOD p ^ 2] := by
  simpa only [pow_zero, mul_one] using
    centralBinom_truncate hp hp3 (d := 0) (k := e) (e := 2) (by omega)
      (by split <;> omega) a

private theorem unit_inverse_power {p x : ℕ} (hp : p.Prime) (hx : x.Coprime p) (e : ℕ) :
    ∃ z : ℕ, z.Coprime p ∧ x * z ≡ 1 [MOD p ^ e] := by
  refine ⟨x ^ ((p ^ e).totient - 1), hx.pow_left _, ?_⟩
  have ht := Nat.totient_pos.mpr (pow_pos hp.pos e)
  rw [← pow_succ', show ((p ^ e).totient - 1).succ = (p ^ e).totient by omega]
  exact Nat.ModEq.pow_totient (hx.pow_right _)

/-- If powers of the unshifted block cover all units modulo p², the shifted
copies above any fixed unit-valued low block cover all units modulo p^e.
The bottom g digits of the index stay fixed while the copy count varies. -/
theorem centralBinom_append_units {p e d g a b y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a < p ^ d) (hb : b < p ^ d) (hg : e + d ≤ g) (he : 0 < e)
    (hgen : ∀ x : ℕ, x.Coprime p → ∃ j : ℕ, centralBinom a ^ j ≡ x [MOD p ^ 2])
    (hunit : (centralBinom b).Coprime p) (hy : y.Coprime p) :
    ∃ u : ℕ, spacedCopies p g a u * p ^ g + b ≡ b [MOD p ^ g] ∧
      centralBinom (spacedCopies p g a u * p ^ g + b) ≡ y [MOD p ^ e] := by
  obtain ⟨E, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let G := centralBinom (a * p ^ (E + 1))
  have hG (x : ℕ) (hx : x.Coprime p) : ∃ j : ℕ, G ^ j ≡ x [MOD p ^ 2] := by
    obtain ⟨j, hj⟩ := hgen x hx
    exact ⟨j, ((centralBinom_shift_square hp hp3 (E + 1) a).pow j).trans hj⟩
  obtain ⟨v, hv, hyv⟩ := unit_inverse_power hp hy (E + 1)
  let c := centralBinom b * v
  have hc : c.Coprime p := hunit.mul_left hv
  obtain ⟨z, hz, hcz⟩ := unit_inverse_power hp hc 2
  obtain ⟨t, ht⟩ := hG z hz
  have h1p : (1 + p).Coprime p := by
    rw [add_comm]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)
  obtain ⟨r, hr⟩ := hG (1 + p) h1p
  have hbase : c * G ^ t ≡ 1 [MOD p] :=
    ((ht.mul_left c).trans hcz).of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨s, hs⟩ := Local.reach hp hp3 hbase hr (Nat.ModEq.refl 1) E
  refine ⟨t + r * s, Nat.add_modEq_right_iff.mpr (dvd_mul_left _ _),
    (centralBinom_append_copies hp hp3 ha hb hg _).trans ?_⟩
  change centralBinom b * G ^ (t + r * s) ≡ y [MOD p ^ (E + 1)]
  have heq : y * c ≡ centralBinom b [MOD p ^ (E + 1)] := by
    rw [show y * c = centralBinom b * (y * v) by unfold c; ring]
    simpa only [mul_one] using hyv.mul_left (centralBinom b)
  refine (heq.symm.mul_right _).trans ?_
  rw [pow_add G t (r * s), pow_mul G r s, mul_assoc y, ← mul_assoc c]
  simpa only [mul_one] using hs.mul_left y

/-- The order conditions on 2 at the two square moduli are met in these tests. -/
theorem shift_square_orders :
    2 ^ 6 % 9 = 1 ∧ (∀ j : Fin 5, 2 ^ (j.val + 1) % 9 ≠ 1) ∧
    2 ^ 20 % 25 = 1 ∧ (∀ j : Fin 19, 2 ^ (j.val + 1) % 25 ≠ 1) := by
  decide +kernel

theorem shift_ternary_test :
    spacedCopies 3 4 1 2 = 82 ∧ centralBinom 82 % 27 = 13 ∧
    (centralBinom 1 ^ 2) % 27 = 4 ∧ ¬ centralBinom 82 ≡ centralBinom 1 ^ 2 [MOD 27] := by
  rw [← two_mul_w (by decide : 1 ≤ 82), w_eq_wFast (by decide : 1 ≤ 82)]
  decide +kernel

theorem shift_quinary_test :
    spacedCopies 5 5 1 2 = 3126 ∧ centralBinom 3126 % 625 = 504 ∧
    (centralBinom 1 ^ 2) % 625 = 4 ∧ ¬ centralBinom 3126 ≡ centralBinom 1 ^ 2 [MOD 625] := by
  rw [← two_mul_w (by decide : 1 ≤ 3126), w_eq_wFast (by decide : 1 ≤ 3126)]
  decide +kernel

#print axioms centralBinom_append_copies
#print axioms centralBinom_unshifted_copies
#print axioms centralBinom_shift_square
#print axioms centralBinom_append_units
#print axioms shift_square_orders
#print axioms shift_ternary_test
#print axioms shift_quinary_test

end WolstenholmeConversePrimePowers.Extension
