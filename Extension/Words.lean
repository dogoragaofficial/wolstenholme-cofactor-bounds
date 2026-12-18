module

public import Extension.Generator

/-! Products of digit blocks at arbitrary precision, even for a fixed base exponent. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Local

open Nat
variable {p k g e b : ℕ}

def push (p g b x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => push p g b x i * p^g + b

theorem product (hp : p.Prime) (hp3 : 3 ≤ p) (hb : b < p^2) (hg : 1+e ≤ g) (x i : ℕ) :
    centralBinom (push p g b x i * p^e) ≡
      centralBinom (x*p^e) * centralBinom (b*p^e)^i [MOD p^e] := by
  induction i with
  | zero => rw [push,pow_zero,mul_one]
  | succ i ih =>
    rw [push,pow_succ (centralBinom _),← mul_assoc]
    exact (centralBinom_two_blocks hp hp3 (d:=e) le_rfl (by split <;> omega)
      (l:=1) hb hg).trans (ih.mul_right _)

theorem final_one (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1+e ≤ g) (x k : ℕ) :
    centralBinom ((x * p^g + 1) * p^k) ≡
      centralBinom (x*p^e) * centralBinom (1*p^k) [MOD p^e] := by
  rw [add_mul,mul_assoc,← pow_add]
  have hx : p^(k+e) ∣ x*p^(g+k) := (pow_dvd_pow p (by omega : k+e ≤ g+k)).mul_left _
  have hb : 1*p^k < p^(k+1) := by
    rw [one_mul]
    exact pow_lt_pow_right₀ hp.one_lt (by omega)
  exact (centralBinom_blocks hp hx hb).trans
    ((centralBinom_truncate hp hp3 (d:=e) (by omega) (by split <;> omega) x).mul_right _)

theorem parity (hp : p.Prime) (hp3 : 3 ≤ p) (g b x i : ℕ) :
    push p g b x i ≡ x + b*i [MOD 2] := by
  have hp1 : p ≡ 1 [MOD 2] := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  induction i with
  | zero => rw [push,mul_zero,add_zero]
  | succ i ih =>
    rw [push,mul_add b, mul_one,← add_assoc]
    have hh := ih.mul (hp1.pow g)
    rw [one_pow,mul_one] at hh
    exact hh.add_right b

def word (p g t : ℕ) :=
  push p g 1 (push p g (p+1) 0 (t+1)) (pad p * (t+1) + 1)

theorem word_properties (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1 ≤ g) (t : ℕ) :
    p^g < word p g t ∧ word p g t ≡ 1 [MOD p] ∧ Odd (word p g t) := by
  let z := push p g (p+1) 0 (t+1)
  have hz : 0 < z := by unfold z; rw [push]; omega
  have hpz (i : ℕ) : 0 < push p g 1 z i := by
    cases i with
    | zero => exact hz
    | succ i => rw [push]; omega
  refine ⟨?_, ?_, Nat.odd_iff.mpr ?_⟩
  · rw [word,push]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (hpz _))
  · rw [word,push]
    exact Nat.add_modEq_right_iff.mpr ((dvd_pow_self p (by omega : g ≠ 0)).mul_left _)
  · have hh : z ≡ 0 [MOD 2] := by
      refine (parity hp hp3 g (p+1) 0 (t+1)).trans ?_
      rw [zero_add,Nat.modEq_zero_iff_dvd]
      exact (even_iff_two_dvd.mp (hp.odd_of_ne_two (by omega)).add_one).mul_right _
    have hd : pad p * (t+1) ≡ 0 [MOD 2] := by
      rw [Nat.modEq_zero_iff_dvd, pad]
      exact (dvd_mul_right 2 _).mul_right _
    have h := (parity hp hp3 g 1 z (pad p*(t+1)+1))
    rw [one_mul] at h
    exact h.trans (hh.add (hd.add_right 1))

theorem word_product (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1+e ≤ g) (k t : ℕ) :
    w (word p g t * p^k) ≡ w (1*p^k) * G p e^(t+1) [MOD p^e] := by
  have h1 := product hp hp3 (by nlinarith : 1 < p^2) hg (push p g (p+1) 0 (t+1))
    (pad p*(t+1))
  have h2 := product hp hp3 (by nlinarith : p+1 < p^2) hg 0 (t+1)
  rw [zero_mul, show centralBinom 0 = 1 by decide, one_mul] at h2
  have h := (final_one hp hp3 hg (push p g 1 (push p g (p+1) 0 (t+1)) (pad p*(t+1))) k).trans
    ((h1.trans (h2.mul_right _)).mul_right _)
  change centralBinom (word p g t * p^k) ≡ _ [MOD p^e] at h
  have hm := (word_properties hp hp3 (by omega : 1 ≤ g) t).1
  have hm' := Nat.lt_trans (pow_pos hp.pos g) hm
  rw [← two_mul_w (Nat.mul_pos hm' (pow_pos hp.pos _))] at h
  apply Nat.ModEq.cancel_left_of_coprime ((cop_two hp hp3).pow_left e)
  refine h.trans ?_
  rw [← mul_assoc, two_mul_w (Nat.mul_pos (by decide : 0 < 1) (pow_pos hp.pos _)), G,
    V,U, mul_pow, ← pow_mul]
  apply congrArg (fun z => z % p^e)
  ring

end WolstenholmeConversePrimePowers.Extension.Local
