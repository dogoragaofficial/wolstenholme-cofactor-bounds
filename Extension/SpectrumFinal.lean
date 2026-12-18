module

public import Extension.PairBounds
public import Extension.Spectrum
public import WolstenholmeConversePrimePowers.PrimePowers

/-!
Sharp cubic thresholds for actual numbers written using the digits zero and one.
The list has t gaps and hence t+1 ones. The bottom one is at position k.
The bound N concerns the reduced cofactor, so fixing k still leaves unbounded
families of distinct inputs.
-/

@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Ones

variable {p : ℕ}

/-- The shift is arbitrary, including zero. -/
theorem shifted_formula_iff (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ) (k y : ℕ) :
    w (value p ds * p^k) ≡ y [MOD p^3] ↔
      (y : ZMod (p^3)) = spectrumValue p ds.length (adj ds) (two ds) := by
  rw [← ZMod.natCast_eq_natCast_iff,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (w_mul_pow_modEq_cube hp hp5 (value p ds) k),
    formula hp hp5 ds]
  exact eq_comm

/-- A single target residue occurs exactly when its arithmetic region is nonempty. -/
theorem cubic_word_iff (hp : p.Prime) (hp5 : 5 ≤ p) (t k y : ℕ) :
    (∃ ds : List ℕ, ds.length = t ∧ w (value p ds * p^k) ≡ y [MOD p^3]) ↔
      ∃ a b : ℕ, admissible t a b ∧ (y : ZMod (p^3)) = spectrumValue p t a b := by
  constructor
  · rintro ⟨ds, rfl, h⟩
    exact ⟨adj ds, two ds, pair_bounds ds, (shifted_formula_iff hp hp5 ds k y).mp h⟩
  · rintro ⟨a, b, hab, h⟩
    obtain ⟨ds, ht, ha, hb⟩ := realize_pair (t := t) (a := a) (b := b) hab
    refine ⟨ds, ht, (shifted_formula_iff hp hp5 ds k y).mpr ?_⟩
    rwa [ht, ha, hb]

/-- A uniform cutoff works for every pair of counts at the given length.
This lets us choose the pair from a single large representative. -/
private theorem spectrum_forced_gap (hp : 2 ≤ p) (ds : List ℕ)
    (h : (p^2+1)^ds.length < value p ds) : ∃ d ∈ ds, 2 ≤ d := by
  induction ds with
  | nil => simp [value] at h
  | cons d ds ih =>
    by_cases hd : 2 ≤ d
    · exact ⟨d, List.mem_cons_self, hd⟩
    have ht : (p^2+1)^ds.length < value p ds := by
      by_contra! hle
      rw [List.length_cons, pow_succ (p^2+1), value] at h
      have hw : p^(d+1) ≤ p^2 := Nat.pow_le_pow_right (by omega) (by omega)
      have hv : 1 ≤ (p^2+1)^ds.length := Nat.one_le_pow _ _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      exact h.not_ge (Nat.add_le_add (Nat.mul_le_mul hle hw) hv)
    obtain ⟨x, hx, hx'⟩ := ih ht
    exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩

/-- Unbounded realizations of one residue are equivalent to one pair strictly
below the upper endpoint. The pair can be kept fixed for every bound N. -/
theorem cubic_unbounded_word_iff (hp : p.Prime) (hp5 : 5 ≤ p) (t k y : ℕ) :
    (∀ N : ℕ, ∃ ds : List ℕ, ds.length = t ∧ N < value p ds ∧
      w (value p ds * p^k) ≡ y [MOD p^3]) ↔
      ∃ a b : ℕ, admissible t a b ∧ admissible t a (b+1) ∧
        (y : ZMod (p^3)) = spectrumValue p t a b := by
  constructor
  · intro h
    obtain ⟨ds, ht, hv, hw⟩ := h ((p^2+1)^t)
    subst t
    have hf := spectrum_forced_gap hp.two_le ds hv
    have hh := (free_pair_bounds_iff (t := ds.length) (a := adj ds) (b := two ds)).mp
      ⟨ds, rfl, rfl, rfl, hf⟩
    exact ⟨_, _, hh.1, hh.2, (shifted_formula_iff hp hp5 ds k y).mp hw⟩
  · rintro ⟨a, b, hab, hf, he⟩ N
    obtain ⟨ds, ht, ha, hb, hv⟩ :=
      (pair_unbounded_iff (t := t) (a := a) (b := b) hp.two_le).mpr ⟨hab, hf⟩ N
    refine ⟨ds, ht, hv, (shifted_formula_iff hp hp5 ds k y).mpr ?_⟩
    rwa [ht, ha, hb]

/-- At fixed shift k every lift occurs exactly from weight (3p-1)/2. -/
theorem cubic_spectrum_iff (hp : p.Prime) (hp5 : 5 ≤ p) (t k : ℕ) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∃ ds : List ℕ, ds.length = t ∧
      w (value p ds * p^k) ≡ y [MOD p^3]) ↔ 3*(p-1) ≤ 2*t := by
  simp only [cubic_word_iff hp hp5, spectrumValue]
  exact admissible_spectrum_iff hp hp5 t

/-- At fixed shift k every lift has unbounded cofactors exactly from weight (3p+1)/2. -/
theorem cubic_unbounded_iff (hp : p.Prime) (hp5 : 5 ≤ p) (t k : ℕ) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∀ N : ℕ, ∃ ds : List ℕ,
      ds.length = t ∧ N < value p ds ∧ w (value p ds * p^k) ≡ y [MOD p^3]) ↔
      3*(p-1)+1 ≤ 2*t := by
  simp only [cubic_unbounded_word_iff hp hp5, spectrumValue]
  exact admissible_free_spectrum_iff hp hp5 t

#print axioms cubic_word_iff
#print axioms cubic_unbounded_word_iff
#print axioms cubic_spectrum_iff
#print axioms cubic_unbounded_iff

end WolstenholmeConversePrimePowers.Extension.Ones
