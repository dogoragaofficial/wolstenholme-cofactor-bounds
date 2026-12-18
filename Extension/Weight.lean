module

public import Extension.Generator

/-! Digit words indexed by the bottom and top positions and the number of gaps.
The proof of the lifting principle is independent of the interaction calculation. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Weight

open Nat
variable {p k d j t x E : ℕ}

inductive Word (p k : ℕ) : ℕ → ℕ → ℕ → Prop where
  | start : Word p k 0 k (p^k)
  | step {t d x g : ℕ} : Word p k t d x → 1 ≤ g →
      Word p k (t+1) (d+g) (p^(d+g)+x)

theorem Word.bounds (hp : p.Prime) (hp3 : 3 ≤ p) (h : Word p k t d x) :
    p^d ≤ x ∧ 2*x < 3*p^d ∧ k ≤ d := by
  induction h with
  | start => have := pow_pos hp.pos k; omega
  | @step t d x g h hg ih =>
    have h1 : 3*p^d ≤ p^(d+g) := by
      rw [pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ (hp3.trans (Nat.le_self_pow (by omega) _))
    omega

theorem Word.reduced (hp : p.Prime) (hp3 : 3 ≤ p) (h : Word p k t d x) :
    ∃ m : ℕ, x = m*p^k ∧ m ≡ 1 [MOD p] := by
  induction h with
  | start => exact ⟨1,by rw [one_mul],.refl _⟩
  | @step t d x g h hg ih =>
    obtain ⟨m,hm,hu⟩ := ih
    have := (h.bounds hp hp3).2.2
    refine ⟨p^(d+g-k)+m, ?_, ?_⟩
    · rw [add_mul,← pow_add,Nat.sub_add_cancel (by omega : k ≤ d+g),hm]
    exact (Nat.add_modEq_right_iff.mpr (dvd_pow_self _ (by omega : d+g-k ≠ 0))).trans hu

def Interaction (p : ℕ) : Prop :=
  ∀ {d j x : ℕ}, 1 ≤ j → p^d ≤ x → 2*x < 3*p^d →
    centralBinom (p^(d+j)+x) ≡ centralBinom x * centralBinom (p^(d+j)) *
      (1+p^j) [MOD p^(j+1)]

def mass (p E x q : ℕ) := centralBinom x * centralBinom (p^E)^q

theorem same_power (hp : p.Prime) (hp3 : 3 ≤ p) {a b : ℕ} (ha : j ≤ a) (hb : j ≤ b) :
    centralBinom (p^a) ≡ centralBinom (p^b) [MOD p^(j+1)] := by
  simpa only [one_mul] using
    (centralBinom_truncate hp hp3 ha (e:=j+1) (by split <;> omega) 1).trans
    (centralBinom_truncate hp hp3 hb (e:=j+1) (by split <;> omega) 1).symm

theorem move (hp : p.Prime) (hp3 : 3 ≤ p) (hI : Interaction p)
    (h : Word p k t d x) (hj : 1 ≤ j) (he : j ≤ E) (q : ℕ) :
    mass p E (p^(d+j)+x) q ≡ mass p E x (q+1) * (1+p^j) [MOD p^(j+1)] := by
  obtain ⟨hl,hu,-⟩ := h.bounds hp hp3
  have hb := (hI hj hl hu).trans (((same_power hp hp3 (Nat.le_add_left _ d) he).mul_left
    (centralBinom x)).mul_right _)
  unfold mass
  rw [pow_succ (centralBinom (p^E)) q]
  convert hb.mul_right (centralBinom (p^E)^q) using 1
  ring

theorem moves (hp : p.Prime) (hp3 : 3 ≤ p) (hI : Interaction p)
    (h : Word p k t d x) (hj : 1 ≤ j) (he : j ≤ E) (q c : ℕ) :
    ∃ D X : ℕ, Word p k (t+c) D X ∧
      mass p E X q ≡ mass p E x (q+c) * (1+p^j)^c [MOD p^(j+1)] := by
  induction c generalizing q with
  | zero => exact ⟨d,x,h,by simp only [pow_zero,mul_one,Nat.add_zero,Nat.ModEq.refl]⟩
  | succ c ih =>
    obtain ⟨D,X,hX,hm⟩ := ih (q+1)
    refine ⟨D+j,p^(D+j)+X,hX.step hj,(move hp hp3 hI hX hj he q).trans ?_⟩
    rw [show q+(c+1)=q+1+c by omega,pow_succ (1+p^j),← mul_assoc]
    exact hm.mul_right _

/-- Fill the remaining slots with gaps so wide that they contribute only the
common single-digit factor. The final gap can be made arbitrarily large. -/
theorem fill (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ E)
    (h : Word p k t d x) (c L : ℕ) :
    ∃ D X : ℕ, Word p k (t+c) D X ∧ (0 < c → L < X) ∧
      centralBinom X ≡ mass p E x c [MOD p^E] := by
  induction c with
  | zero => exact ⟨d,x,h,by omega,by rw [mass,pow_zero,mul_one]⟩
  | succ c ih =>
    obtain ⟨D,X,hX,-,hc⟩ := ih
    let g := E+L
    have hg : E ≤ g := by unfold g; omega
    have hl : L < p^(D+g) := (Nat.lt_two_pow_self (n:=L)).trans_le
      ((Nat.pow_le_pow_left hp.two_le L).trans (Nat.pow_le_pow_right hp.pos (by unfold g; omega)))
    refine ⟨D+g,p^(D+g)+X,hX.step (by omega),by omega,?_⟩
    have hx : X < p^(D+1) := by
      have := (hX.bounds hp hp3).2.1
      rw [pow_succ]
      nlinarith
    have hz := centralBinom_blocks hp (pow_dvd_pow p (by omega : D+E ≤ D+g)) hx
    have heq : centralBinom (p^(D+g)) ≡ centralBinom (p^E) [MOD p^E] :=
      (same_power hp hp3 (by omega : E ≤ D+g) le_rfl).of_dvd
        (pow_dvd_pow _ (by omega : E ≤ E+1))
    refine hz.trans ?_
    rw [mul_comm (centralBinom (p^(D+g))),mass,pow_succ (centralBinom (p^E)) c,← mul_assoc]
    exact hc.mul heq

end WolstenholmeConversePrimePowers.Extension.Weight
