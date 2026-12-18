module

public import Extension.Principal
public import Extension.StructuralLift

/-! Two blocks, 1 and 11 in base p, give a principal unit generator at every odd prime. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Local

open Nat
variable {p k : ℕ}

def pad (p : ℕ) := 2 * ((p^2).totient - 1)
def U (p k : ℕ) := centralBinom (1 * p^k)
def V (p k : ℕ) := centralBinom ((p+1) * p^k)
def G (p k : ℕ) := V p k * U p k ^ pad p

theorem cop_two (hp : p.Prime) (hp3 : 3 ≤ p) : Nat.Coprime p 2 :=
  hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

theorem single (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) : U p k ≡ 2 [MOD p^2] := by
  simpa only [U, pow_zero, mul_one, show centralBinom 1 = 2 by decide] using
    centralBinom_truncate hp hp3 (d := 0) (k := k) (e := 2) (by omega)
      (by split <;> omega) 1

theorem double (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) : V p k ≡ 4*(1+p) [MOD p^2] := by
  have ht := centralBinom_truncate hp hp3 (d := 0) (k := k) (e := 2) (by omega)
    (by split <;> omega) (p+1)
  rw [pow_zero,mul_one] at ht
  apply ht.trans
  have hcp : Nat.Coprime p (p+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  apply Nat.ModEq.cancel_left_of_coprime (hcp.pow_left 2)
  rw [Nat.succ_mul_centralBinom_succ]
  have hu := single hp hp3 1
  rw [U, one_mul, pow_one] at hu
  refine (hu.mul_left _).trans ?_
  rw [show (p+1)*(4*(1+p)) = 2*(2*p+1)*2+p^2*4 by ring]
  exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm

theorem generator (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) :
    G p k ≡ 1+p [MOD p^2] := by
  refine ((double hp hp3 k).mul ((single hp hp3 k).pow (pad p))).trans ?_
  have hφ : 1 ≤ (p^2).totient := Nat.totient_pos.mpr (pow_pos hp.pos _)
  have he : 4*(1+p)*2^pad p = (1+p)*(2^((p^2).totient))^2 := by
    rw [← pow_mul, show (p^2).totient*2 = pad p + 2 by unfold pad; omega, pow_add]
    ring
  rw [he]
  have hx := ((Nat.ModEq.pow_totient ((cop_two hp hp3).symm.pow_right 2)).pow 2).mul_left (1+p)
  rwa [one_pow,mul_one] at hx

end WolstenholmeConversePrimePowers.Extension.Local
