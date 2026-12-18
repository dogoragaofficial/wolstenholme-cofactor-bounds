module

public import Extension.WeightFinal

/-! Any sufficiently rich initial set of words can jump-start the lift.
At precision three the exact spectrum saves half a stage of gaps. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Weight

open Nat
variable {p t y E b k : ℕ}

def CubicSeed (p k b : ℕ) : Prop := ∀ z : ℕ, z ≡ 2^b [MOD p] →
  ∃ d x : ℕ, Word p k b d x ∧ w x ≡ z [MOD p^3]

theorem remove_suffix (hp : p.Prime) (hp3 : 3 ≤ p) (E b q y : ℕ)
    (hy : y ≡ 2^(b+q) [MOD p]) :
    ∃ z : ℕ, z ≡ 2^b [MOD p] ∧ z * centralBinom (p^E)^q ≡ y [MOD p^3] := by
  let u := centralBinom (p^E)^q
  have hh : u ≡ 2^q [MOD p] := by
    have h : centralBinom (p^E) ≡ 2 [MOD p] := by
      simpa only [one_mul,Nat.zero_add,pow_zero,pow_one,show centralBinom 1 = 2 by decide] using
        same_power hp hp3 (Nat.zero_le E) (Nat.zero_le 0)
    exact h.pow q
  have hc : Nat.Coprime p u := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact (hp.coprime_iff_not_dvd.mp (Local.cop_two hp hp3))
      (hp.dvd_of_dvd_pow ((hh.dvd_iff dvd_rfl).mp hd))
  let _ : NeZero (p^3) := ⟨(pow_pos hp.pos 3).ne'⟩
  obtain ⟨z,hz⟩ := ZMod.natCast_zmod_surjective (n:=p^3) ((y : ZMod (p^3)) * (u : ZMod (p^3))⁻¹)
  have he : z * u ≡ y [MOD p^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,hz,mul_assoc,mul_comm _ (u : ZMod (p^3)),
      ZMod.coe_mul_inv_eq_one _ (hc.symm.pow_right 3),mul_one]
  refine ⟨z,?_,he⟩
  apply Nat.ModEq.cancel_right_of_coprime hc
  rw [pow_add] at hy
  exact ((he.of_dvd (dvd_pow_self _ (by decide : 3 ≠ 0))).trans hy).trans (hh.symm.mul_left _)

theorem seeded_stages (hp : p.Prime) (hp3 : 3 ≤ p) (hs : CubicSeed p k b)
    (hy : y ≡ 2^t [MOD p]) {i : ℕ} (hi : i+3 ≤ E) (ht : b+i*(p-1) ≤ t) :
    ∃ a d x : ℕ, a ≤ b+i*(p-1) ∧ Word p k a d x ∧ mass p E x (t-a) ≡ 2*y [MOD p^(i+3)] := by
  induction i with
  | zero =>
    simp only [zero_mul,add_zero] at ht ⊢
    obtain ⟨z,hz,hz'⟩ := remove_suffix hp hp3 E b (t-b) y (by rwa [Nat.add_sub_of_le ht])
    obtain ⟨d,x,hx,hw⟩ := hs z hz
    refine ⟨b,d,x,le_rfl,hx,?_⟩
    have hpos := lt_of_lt_of_le (pow_pos hp.pos d) (hx.bounds hp hp3).1
    rw [mass, ← two_mul_w hpos, mul_assoc]
    exact ((hw.mul_right _).trans hz').mul_left 2
  | succ i ih =>
    rw [Nat.succ_mul] at ht ⊢
    obtain ⟨a,d,x,ha,hx,hm⟩ := ih (by omega) (by omega)
    have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hunit : ¬ p ∣ mass p E x (t-a) := by
      intro hd
      have hy' := (hm.of_dvd (dvd_pow_self p (by omega : i+3 ≠ 0))).trans (hy.mul_left 2)
      have hd' := (hy'.dvd_iff dvd_rfl).mp hd
      exact (hp.dvd_mul.mp hd').elim h2 (fun h => h2 (hp.dvd_of_dvd_pow h))
    obtain ⟨c,hc,he⟩ := correct_digit hp (by omega : 1 ≤ i+3) hunit hm
    have hI : Interaction p := fun hj hl hu => append_interaction hp hp3 hj hl hu
    obtain ⟨D,X,hX,hf⟩ := moves hp hp3 hI hx (by omega : 1 ≤ i+3)
      (by omega : i+3 ≤ E) (t-(a+c)) c
    rw [show t-(a+c)+c=t-a by omega] at hf
    exact ⟨a+c,D,X,by omega,hX,hf.trans he⟩

theorem seeded_coverage (hp : p.Prime) (hp3 : 3 ≤ p) (hs : CubicSeed p k b)
    (he : 3 ≤ E) (ht : b+(E-3)*(p-1) ≤ t) (hy : y ≡ 2^t [MOD p]) (L : ℕ) :
    ∃ d x : ℕ, Word p k t d x ∧ (b+(E-3)*(p-1) < t → L < x) ∧ w x ≡ y [MOD p^E] := by
  obtain ⟨a,d,x,ha,hx,hm⟩ := seeded_stages hp hp3 hs hy (by omega : E-3+3 ≤ E) ht
  rw [Nat.sub_add_cancel he] at hm
  obtain ⟨D,X,hX,hL,hf⟩ := fill hp hp3 (by omega : 1 ≤ E) hx (t-a) L
  rw [Nat.add_sub_of_le (by omega : a ≤ t)] at hX
  have hpos := lt_of_lt_of_le (pow_pos hp.pos D) (hX.bounds hp hp3).1
  rw [← two_mul_w hpos] at hf
  exact ⟨D,X,hX,fun _ => hL (by omega),
    Nat.ModEq.cancel_left_of_coprime ((Local.cop_two hp hp3).pow_left E) (hf.trans hm)⟩

end WolstenholmeConversePrimePowers.Extension.Weight
