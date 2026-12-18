module

public import WolstenholmeConversePrimePowers.Kernel

/-!
A fifth-digit obstruction to a uniform shift rule. The two positive cofactors
have three ternary ones, with positions {0,1,5} and {0,5,6}. Both have one
adjacent pair and no pair at distance two. Their unshifted residues agree
modulo 3^5 but the residues after multiplication by 3 differ.
-/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension

theorem shift_collision :
    247 = 1 + 3 + 3^5 ∧ 973 = 1 + 3^5 + 3^6 ∧
    w 247 % 243 = 52 ∧ w 973 % 243 = 52 ∧
    w (247 * 3) % 243 = 115 ∧ w (973 * 3) % 243 = 34 := by
  rw [w_eq_wFast (by decide : 1 ≤ 247), w_eq_wFast (by decide : 1 ≤ 973),
      w_eq_wFast (by decide : 1 ≤ 247 * 3), w_eq_wFast (by decide : 1 ≤ 973 * 3)]
  decide +kernel

theorem no_uniform_shift :
    ¬ ∃ f : ℕ → ℕ, ∀ m : ℕ, (m = 247 ∨ m = 973) →
      w (m * 3) % 243 = f (w m % 243) := by
  rintro ⟨f, hf⟩
  obtain ⟨_, _, ha, hb, hc, hd⟩ := shift_collision
  have x := hf 247 (Or.inl rfl)
  have y := hf 973 (Or.inr rfl)
  rw [ha,hc] at x
  rw [hb,hd] at y
  exact (by decide : (115 : ℕ) ≠ 34) (x.trans y.symm)

end WolstenholmeConversePrimePowers.Extension
