module

public import Extension.Obstruction
public import Extension.SmallAudit
public import Extension.StructuralTernary

/-! Exact tests of tempting stronger statements. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension

/-- Adding another ternary example to (9,37): Lucas at each prime passes,
but the extra digit modulo 9 rejects this row. -/
theorem radical_243 :
    w (243*2917) ≡ 1 [MOD 3] ∧ w (243*2917) ≡ 1 [MOD 2917] ∧
    w (243*2917) ≡ 7 [MOD 9] ∧ ¬ PassesC (243*2917) 1 := by
  have h9 : w (243*2917) ≡ 7 [MOD 9] := by
    rw [mul_comm,show 243 = 3^5 by decide]
    refine (w_mul_three_pow_modEq_nine 2917 5).trans ?_
    rw [w_eq_wFast (by decide : 1 ≤ 2917)]
    decide +kernel
  refine ⟨(h9.of_dvd (by decide : 3 ∣ 9)).trans (by decide), ?_, h9, ?_⟩
  · have hp : Nat.Prime 2917 := tdPrime_sound (by decide +kernel)
    have h := w_mul_pow_modEq_cube hp (by decide) 243 1
    rw [pow_one] at h
    apply (h.of_dvd (by decide : 2917 ∣ 2917^3)).trans
    rw [w_eq_wFast (by decide : 1 ≤ 243)]
    decide +kernel
  · intro hc
    have hh : w (243*2917) ≡ 1 [MOD 9] := Nat.ModEq.of_dvd (by decide) hc
    exact absurd (h9.symm.trans hh) (by decide)

private theorem lucas_reject {m p : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hz : lucasMod p (2*m-1) (m-1) = 0) : ¬ PassesC m 1 := by
  intro hc
  rw [lucasMod_eq hp] at hz
  have hh : w m ≡ 1 [MOD p] := Nat.ModEq.of_dvd (by rw [pow_one]; exact hd) hc
  unfold Nat.ModEq w at hh
  rw [hz, Nat.mod_eq_of_lt hp.one_lt] at hh
  contradiction

theorem sparse_seven :
    w (943993 * 7^3) ≡ 1 [MOD 7^3] ∧ ¬ PassesC (943993 * 7^3) 1 := by
  constructor
  · refine (w_mul_pow_modEq_cube (by decide : Nat.Prime 7) (by decide) 943993 3).trans ?_
    have h := Ones.formula (by decide : Nat.Prime 7) (by decide) [0,0,0,0,1,0]
    rw [show Ones.value 7 [0,0,0,0,1,0] = 943993 by decide] at h
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [h]
    decide +kernel
  · exact lucas_reject (by decide : Nat.Prime 17) (by decide) (by decide +kernel)

theorem sparse_five :
    w 16281 ≡ 101 [MOD 5^3] ∧ w 16281 ≡ 1 [MOD 5^2] := by
  have h := Ones.formula (by decide : Nat.Prime 5) (by decide) [0,0,1,1]
  rw [show Ones.value 5 [0,0,1,1] = 16281 by decide] at h
  have h1 : w 16281 ≡ 101 [MOD 5^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [h]
    decide +kernel
  exact ⟨h1,(h1.of_dvd (by decide : 5^2 ∣ 5^3)).trans (by decide)⟩

theorem ternary_five :
    w (121*27) ≡ 1 [MOD 27] ∧ w (121*27) ≡ 8 [MOD 11] := by
  rw [w_eq_wFast (by decide : 1 ≤ 121*27)]
  decide +kernel

#print axioms sparse_seven
#print axioms sparse_five
#print axioms radical_243
end WolstenholmeConversePrimePowers.Extension
