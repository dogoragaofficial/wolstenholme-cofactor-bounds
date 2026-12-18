module

public import Extension.Weight
public import Extension.Correction

/-! Digit budget for lifting, with an explicit one-digit correction at each stage. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Weight

open Nat
variable {p t y E : ℕ}

theorem started (hp : p.Prime) (hp3 : 3 ≤ p) (hy : y ≡ 2^t [MOD p]) (k E : ℕ) :
    mass p E (p^k) t ≡ 2*y [MOD p] := by
  have h (u : ℕ) : centralBinom (p^u) ≡ 2 [MOD p] := by
    simpa only [one_mul,Nat.zero_add,pow_zero,pow_one,show centralBinom 1 = 2 by decide] using
      same_power hp hp3 (Nat.zero_le u) (Nat.zero_le 0)
  exact ((h k).mul ((h E).pow t)).trans (hy.symm.mul_left 2)

/-- After i stages we have fixed i+1 digits, at a cost of at most i(p-1) gaps. -/
theorem stages (hp : p.Prime) (hp3 : 3 ≤ p) (hI : Interaction p)
    (hy : y ≡ 2^t [MOD p]) (k : ℕ) {i : ℕ} (hi : i+1 ≤ E) (ht : i*(p-1) ≤ t) :
    ∃ a d x : ℕ, a ≤ i*(p-1) ∧ Word p k a d x ∧ mass p E x (t-a) ≡ 2*y [MOD p^(i+1)] := by
  induction i with
  | zero =>
    exact ⟨0,k,p^k,by omega,.start,by rw [pow_one,Nat.sub_zero]; exact started hp hp3 hy k E⟩
  | succ i ih =>
    rw [Nat.succ_mul] at ht ⊢
    obtain ⟨a,d,x,ha,hx,hm⟩ := ih (by omega) (by omega)
    have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hunit : ¬ p ∣ mass p E x (t-a) := by
      intro hd
      have hy' := (hm.of_dvd (dvd_pow_self p (Nat.succ_ne_zero _))).trans (hy.mul_left 2)
      have hd' := (hy'.dvd_iff dvd_rfl).mp hd
      exact (hp.dvd_mul.mp hd').elim h2 (fun h => h2 (hp.dvd_of_dvd_pow h))
    obtain ⟨c,hc,he⟩ := correct_digit hp (by omega : 1 ≤ i+1) hunit hm
    obtain ⟨D,X,hX,hf⟩ := moves hp hp3 hI hx (by omega : 1 ≤ i+1)
      (by omega : i+1 ≤ E) (t-(a+c)) c
    rw [show t-(a+c)+c=t-a by omega] at hf
    exact ⟨a+c,D,X,by omega,hX,hf.trans he⟩

theorem lift_of_interaction (hp : p.Prime) (hp3 : 3 ≤ p) (hI : Interaction p)
    (he : 1 ≤ E) (ht : (E-1)*(p-1) ≤ t) (hy : y ≡ 2^t [MOD p]) (k L : ℕ) :
    ∃ d x : ℕ, Word p k t d x ∧ ((E-1)*(p-1) < t → L < x) ∧ w x ≡ y [MOD p^E] := by
  obtain ⟨a,d,x,ha,hx,hm⟩ := stages hp hp3 hI hy k (by omega : E-1+1 ≤ E) ht
  rw [Nat.sub_add_cancel he] at hm
  obtain ⟨D,X,hX,hL,hf⟩ := fill hp hp3 he hx (t-a) L
  rw [Nat.add_sub_of_le (by omega : a ≤ t)] at hX
  have hpos := lt_of_lt_of_le (pow_pos hp.pos D) (hX.bounds hp hp3).1
  rw [← two_mul_w hpos] at hf
  exact ⟨D,X,hX,fun _ => hL (by omega),
    Nat.ModEq.cancel_left_of_coprime ((Local.cop_two hp hp3).pow_left E) (hf.trans hm)⟩

end WolstenholmeConversePrimePowers.Extension.Weight
