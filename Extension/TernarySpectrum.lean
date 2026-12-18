module

public import Extension.SpectrumFinal
public import Extension.TernaryFormula

/-!
Sharp cubic coverage for every odd prime. At 3 the correction is a translation
depending only on the fixed weight and shift. Its reduction modulo 3 is zero.
-/

@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Ones

private def ternaryOffset (t k : ℕ) : ZMod (3^3) :=
  (2 : ZMod (3^3))^t * 9 * ↑(t + if k = 0 then 0 else 1 : ℕ)

private theorem ternary_same_low {x y t k : ℕ}
    (h : (x : ZMod (3^3)) = y + ternaryOffset t k) : x ≡ y [MOD 3] := by
  let f := ZMod.castHom (show 3 ∣ 3^3 by decide) (ZMod 3)
  have he := congrArg f h
  have hn : (9 : ZMod 3) = 0 := by decide
  simp only [ternaryOffset, map_natCast, map_add, map_mul, map_ofNat, hn,
    mul_zero, zero_mul, add_zero] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he

/-- If all gaps have length at most two, the word is bounded in terms of t alone. -/
private theorem ternary_bounded (ds : List ℕ) (h : ¬∃ d ∈ ds, 2 ≤ d) :
    value 3 ds ≤ 10^ds.length := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    have hv := ih (fun ⟨x, hx, hx'⟩ => h ⟨x, List.mem_cons_of_mem _ hx, hx'⟩)
    have hpos := value_pos 3 ds
    rw [value, List.length_cons, pow_succ 10]
    match d with
    | 0 => norm_num; omega
    | 1 => norm_num; omega
    | d+2 => exact False.elim (h ⟨_, List.mem_cons_self, by omega⟩)

/-- f = 0 asks for any representative and f = 1 for arbitrarily large ones. -/
private theorem ternary_range_iff (t k f : ℕ) (hf : f ≤ 1) :
    (∀ y : ℕ, y ≡ 2^t [MOD 3] → ∀ N : ℕ, ∃ ds : List ℕ, ds.length = t ∧
      (f = 1 → N < value 3 ds) ∧ w (value 3 ds * 3^k) ≡ y [MOD 3^3]) ↔
      3*(3-1)+f ≤ 2*t := by
  rw [← odd_admissible_range_iff Nat.prime_three le_rfl t f hf]
  constructor
  · intro h y hy
    obtain ⟨z, hz⟩ := ZMod.natCast_zmod_surjective
      ((y : ZMod (3^3)) + ternaryOffset t k)
    obtain ⟨ds, ht, hv, hw⟩ := h z ((ternary_same_low hz).trans hy) (10^t)
    subst t
    have hab : admissible ds.length (adj ds) (two ds) := pair_bounds ds
    have hfree : admissible ds.length (adj ds) (two ds + f) := by
      by_cases h1 : f = 1
      · rw [h1]
        have hg : ∃ d ∈ ds, 2 ≤ d := by
          by_contra hn
          exact (hv h1).not_ge (ternary_bounded ds hn)
        exact (free_pair_bounds_iff.mp ⟨ds, rfl, rfl, rfl, hg⟩).2
      · rwa [show f = 0 by omega, Nat.add_zero]
    refine ⟨_, _, hab, hfree, ?_⟩
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hw
    rw [ternary_formula, hz] at he
    exact (add_right_cancel he).symm
  · intro h y hy N
    obtain ⟨z, hz⟩ := ZMod.natCast_zmod_surjective
      ((y : ZMod (3^3)) - ternaryOffset t k)
    have hsum : (y : ZMod (3^3)) = z + ternaryOffset t k := (eq_sub_iff_add_eq.mp hz).symm
    obtain ⟨a, b, hab, hfree, he⟩ := h z ((ternary_same_low hsum).symm.trans hy)
    obtain ⟨ht, ha, hb⟩ := pairWord_spec (t := t) (a := a) (b := b) N hab
    refine ⟨_, ht, ?_, ?_⟩
    · intro h1
      rw [h1] at hfree
      exact (by omega : N < N+2).trans
        (pair_value_gt (by decide : 2 ≤ 3) (pairWord_mem (t := t) (a := a) (b := b) N hfree))
    · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [ternary_formula, ht, ha, hb, hsum, he, ternaryOffset]

variable {p : ℕ}

/-- The shift k can be held fixed at any nonnegative integer. -/
theorem odd_cubic_spectrum_iff (hp : p.Prime) (hp3 : 3 ≤ p) (t k : ℕ) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∃ ds : List ℕ, ds.length = t ∧
      w (value p ds * p^k) ≡ y [MOD p^3]) ↔ 3*(p-1) ≤ 2*t := by
  by_cases hp5 : 5 ≤ p
  · exact cubic_spectrum_iff hp hp5 t k
  have hn : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have he : p = 3 := by omega
  subst p
  simpa using ternary_range_iff t k 0 (by decide)

/-- Every lift has unbounded cofactors precisely one digit weight later. -/
theorem odd_cubic_unbounded_iff (hp : p.Prime) (hp3 : 3 ≤ p) (t k : ℕ) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∀ N : ℕ, ∃ ds : List ℕ,
      ds.length = t ∧ N < value p ds ∧ w (value p ds * p^k) ≡ y [MOD p^3]) ↔
      3*(p-1)+1 ≤ 2*t := by
  by_cases hp5 : 5 ≤ p
  · exact cubic_unbounded_iff hp hp5 t k
  have hn : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have he : p = 3 := by omega
  subst p
  simpa using ternary_range_iff t k 1 (by decide)

#print axioms odd_cubic_spectrum_iff
#print axioms odd_cubic_unbounded_iff

end WolstenholmeConversePrimePowers.Extension.Ones
