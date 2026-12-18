module

public import Extension.WeightLift
public import Extension.Interaction

/-! Coverage at a prescribed number of ones. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Weight

open Nat
variable {p t y E k d x : ℕ}

theorem Word.parity (hp : p.Prime) (hp3 : 3 ≤ p) (h : Word p k t d x) :
    x ≡ t+1 [MOD 2] := by
  have h1 (e : ℕ) : p^e ≡ 1 [MOD 2] := by
    have hu : p ≡ 1 [MOD 2] := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    simpa only [one_pow] using hu.pow e
  induction h with
  | start => exact h1 _
  | @step t d x g h hg ih =>
    rw [add_comm (p^(d+g))]
    exact ih.add (h1 _)

/-- Every possible lift occurs. If one spare position is available the word
can exceed an arbitrary limit L. The bottom exponent k is fixed in advance. -/
theorem coverage (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ E)
    (ht : (E-1)*(p-1) ≤ t) (hy : y ≡ 2^t [MOD p]) (k L : ℕ) :
    ∃ d x : ℕ, Word p k t d x ∧ ((E-1)*(p-1) < t → L < x) ∧ w x ≡ y [MOD p^E] :=
  lift_of_interaction hp hp3 (fun hj hl hu => append_interaction hp hp3 hj hl hu) he ht hy k L

theorem fixed_weight (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ E)
    (hy : y ≡ 1 [MOD p]) (k L : ℕ) :
    ∃ d m : ℕ, L < m ∧ ¬ p ∣ m ∧ Odd m ∧ Word p k (E*(p-1)) d (m*p^k) ∧
      w (m*p^k) ≡ y [MOD p^E] := by
  have hf : 2^(E*(p-1)) ≡ 1 [MOD p] := by
    have h := (Nat.ModEq.pow_totient (Local.cop_two hp hp3).symm).pow E
    rwa [Nat.totient_prime hp,← pow_mul,mul_comm (p-1),one_pow] at h
  have hgt : (E-1)*(p-1) < E*(p-1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨d,x,hx,hl,hw⟩ := coverage hp hp3 he hgt.le (hy.trans hf.symm) k (L*p^k)
  obtain ⟨m,rfl,hu⟩ := hx.reduced hp hp3
  have hm := Nat.lt_of_mul_lt_mul_right (hl hgt)
  have heven : Even (E*(p-1)) := by
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Even.mul_left (Nat.even_iff.mpr (by omega : (p-1)%2=0)) E
  have hodd : Odd (m*p^k) := Nat.odd_iff.mpr
    ((hx.parity hp hp3).trans (Nat.add_modEq_right_iff.mpr (even_iff_two_dvd.mp heven)))
  exact ⟨d,m,hm,fun h => hp.not_dvd_one ((hu.dvd_iff dvd_rfl).mp h),
    (Nat.odd_mul.mp hodd).1,hx,hw⟩

#print axioms coverage
#print axioms fixed_weight
end WolstenholmeConversePrimePowers.Extension.Weight
