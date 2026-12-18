module

public import Extension.Ones

/-!
Sharp thresholds for the cubic residue spectrum. Here t is the number of gaps,
one less than the number of ones. The proofs use the arithmetic region only.
-/

@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Ones

/-- Feasible counts of pairs of ones at distances one and two. -/
def admissible (t a b : ℕ) : Prop :=
  a ≤ t ∧ (if a = 0 then b ≤ t else 2*a ≤ b+t+1 ∧ b < t)

variable {p t a b : ℕ}

/-- The cubic residue written in the coordinates of the digit formula. -/
def spectrumValue (p t a b : ℕ) : ZMod (p^3) :=
  2^t * jet (p : ZMod (p^3)) a ((b : ZMod (p^3)) - a + a.choose 2)

private theorem spectrum_coprime (hp : p.Prime) (hp3 : 3 ≤ p) (t : ℕ) :
    Nat.Coprime p (2^t) :=
  Nat.Coprime.pow_right t (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)))

private theorem spectrum_unit (hp : p.Prime) (hp3 : 3 ≤ p) (t : ℕ) :
    IsUnit ((2 : ZMod (p^3)) ^ t) := by
  have hc := (spectrum_coprime hp hp3 t).symm.pow_right 3
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime _ _).mpr hc

/-- The factor p² identifies precisely one digit of its coefficient in the cube. -/
private theorem spectrum_top_iff (hp : p.Prime) (x y : ℕ) :
    (p : ZMod (p^3))^2 * x = (p : ZMod (p^3))^2 * y ↔ x ≡ y [MOD p] := by
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff,
    show p^3 = p^2*p from pow_succ _ 2]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ hp.ne_zero)

private theorem spectrum_low (p t a b : ℕ) {y : ℕ}
    (hy : (y : ZMod (p^3)) = spectrumValue p t a b) : y ≡ 2^t [MOD p] := by
  let f := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have he := congrArg f hy
  simp only [spectrumValue, jet, map_natCast, map_mul, map_pow, map_ofNat, map_add,
    map_one, ZMod.natCast_self, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
    mul_one, Nat.cast_pow, Nat.cast_ofNat] at he ⊢
  exact he

/-- Equal residues agree in a modulo p. With a fixed they agree in b modulo p. -/
theorem odd_spectrum_coordinates (hp : p.Prime) (hp3 : 3 ≤ p) {c d : ℕ}
    (he : spectrumValue p t a b = spectrumValue p t c d) :
    a ≡ c [MOD p] ∧ (a = c → b ≡ d [MOD p]) := by
  unfold spectrumValue jet at he
  have h := (spectrum_unit hp hp3 t).mul_left_cancel he
  have hn := nilpotent p
  constructor
  · apply (spectrum_top_iff hp a c).mp
    linear_combination (p : ZMod (p^3)) * h -
      ((b : ZMod (p^3)) - a + a.choose 2 - (d - (c : ZMod (p^3)) + c.choose 2)) * hn
  · intro ha
    subst c
    apply (spectrum_top_iff hp b d).mp
    linear_combination h

/-- Remove the invertible factor 2^t, then split the remaining two digits. -/
private theorem spectrum_split (hp : p.Prime) (hp3 : 3 ≤ p) {y : ℕ}
    (hy : y ≡ 2^t [MOD p]) :
    ∃ a c : ℕ, a < p ∧ (y : ZMod (p^3)) = 2^t * jet (p : ZMod (p^3)) a c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let u := (2 : ZMod (p^3))^t
  have hu : u * u⁻¹ = 1 := by
    have hc := (spectrum_coprime hp hp3 t).symm.pow_right 3
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one _ hc
  obtain ⟨z, hz⟩ := ZMod.natCast_zmod_surjective (n := p^3) (u⁻¹ * (y : ZMod (p^3)))
  have he : (y : ZMod (p^3)) = 2^t * z := by
    change (y : ZMod (p^3)) = u * z
    rw [hz, ← mul_assoc, hu, one_mul]
  have hmod : 2^t * z ≡ y [MOD p^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact he.symm
  have hz1 : z ≡ 1 [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime (spectrum_coprime hp hp3 t)
    rw [mul_one]
    exact (hmod.of_dvd (dvd_pow_self p (by decide : 3 ≠ 0))).trans hy
  have h1 : z = 1 + p * (z / p) := by
    have hm := Nat.mod_add_div z p
    rw [Nat.mod_eq_of_modEq hz1 hp.one_lt] at hm
    exact hm.symm
  have h2 := Nat.mod_add_div (z / p) p
  refine ⟨z / p % p, z / p / p, Nat.mod_lt _ hp.pos, ?_⟩
  rw [he]
  congr 1
  have hid : z = 1 + p * (z / p % p) + p^2 * (z / p / p) := by
    linear_combination h1 - p*h2
  unfold jet
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] using
    congrArg (fun n : ℕ => (n : ZMod (p^3))) hid

/-- The third digit can be selected in any interval of p consecutive values. -/
private theorem spectrum_select (hp : p.Prime) (a c start : ℕ) :
    ∃ b : ℕ, start ≤ b ∧ b < start+p ∧
      jet (p : ZMod (p^3)) a c =
        jet (p : ZMod (p^3)) a ((b : ZMod (p^3)) - a + a.choose 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let r := (c : ZMod p) + a - a.choose 2 - start
  have hr := r.val_lt
  let b := start + r.val
  have hb : (c + a) ≡ (b + a.choose 2) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp only [b]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val]
    dsimp only [r]
    ring
  have h := (spectrum_top_iff hp _ _).mpr hb
  push_cast at h
  refine ⟨b, Nat.le_add_right _ _, Nat.add_lt_add_left hr _, ?_⟩
  unfold jet
  linear_combination h

/-- Reserving f = 1 removes the upper endpoint of each nonempty interval.
For f = 0 this is ordinary coverage. -/
theorem odd_admissible_range_iff (hp : p.Prime) (hp3 : 3 ≤ p) (t f : ℕ) (hf : f ≤ 1) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∃ a b : ℕ, admissible t a b ∧
      admissible t a (b+f) ∧ (y : ZMod (p^3)) = spectrumValue p t a b) ↔
      3*(p-1)+f ≤ 2*t := by
  constructor
  · intro hs
    by_contra ht
    have : NeZero p := ⟨hp.ne_zero⟩
    -- At a = p-1 the missing next digit would require b = t-f modulo p.
    obtain ⟨y, hy⟩ := ZMod.natCast_zmod_surjective (spectrumValue p t (p-1) (t-f))
    obtain ⟨a, b, hab, hfree, he⟩ := hs y (spectrum_low _ _ _ _ hy)
    obtain ⟨ha, hb⟩ := odd_spectrum_coordinates hp hp3 (he.symm.trans hy)
    have hat := hab.1
    have hae : a = p-1 := le_antisymm (ha.le_of_lt_add (by omega))
      (ha.symm.le_of_lt_add (by omega))
    have hn : a ≠ 0 := by omega
    unfold admissible at hab hfree
    rw [ite_eq_right hn] at hab hfree
    have := (hb hae).add_le_of_lt (by omega)
    omega
  · intro ht y hy
    obtain ⟨a,c,ha,he⟩ := spectrum_split hp hp3 hy
    obtain ⟨b,hb,hb',h⟩ := spectrum_select hp a c (t-p-f)
    refine ⟨a,b,?_,?_,?_⟩
    · unfold admissible
      split <;> omega
    · unfold admissible
      split <;> omega
    · rw [he, h]
      rfl

/-- The arithmetic criteria apply without correction to the digit formula for p ≥ 5. -/
theorem spectrum_coordinates (hp : p.Prime) (hp5 : 5 ≤ p) {c d : ℕ}
    (he : spectrumValue p t a b = spectrumValue p t c d) :
    a ≡ c [MOD p] ∧ (a = c → b ≡ d [MOD p]) :=
  odd_spectrum_coordinates hp (by omega) he

theorem admissible_range_iff (hp : p.Prime) (hp5 : 5 ≤ p) (t f : ℕ) (hf : f ≤ 1) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∃ a b : ℕ, admissible t a b ∧
      admissible t a (b+f) ∧ (y : ZMod (p^3)) = spectrumValue p t a b) ↔
      3*(p-1)+f ≤ 2*t :=
  odd_admissible_range_iff hp (by omega) t f hf

/-- All lifts of the first digit occur precisely from weight (3p-1)/2. -/
theorem admissible_spectrum_iff (hp : p.Prime) (hp5 : 5 ≤ p) (t : ℕ) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∃ a b : ℕ, admissible t a b ∧
      (y : ZMod (p^3)) = 2^t * jet (p : ZMod (p^3)) a
        ((b : ZMod (p^3)) - a + a.choose 2)) ↔ 3*(p-1) ≤ 2*t := by
  simpa only [Nat.add_zero, and_self_left, spectrumValue] using
    admissible_range_iff hp hp5 t 0 (by decide)

/-- Every lift has a representative with a free gap precisely from weight (3p+1)/2. -/
theorem admissible_free_spectrum_iff (hp : p.Prime) (hp5 : 5 ≤ p) (t : ℕ) :
    (∀ y : ℕ, y ≡ 2^t [MOD p] → ∃ a b : ℕ, admissible t a b ∧ admissible t a (b+1) ∧
      (y : ZMod (p^3)) = 2^t * jet (p : ZMod (p^3)) a
        ((b : ZMod (p^3)) - a + a.choose 2)) ↔ 3*(p-1)+1 ≤ 2*t :=
  admissible_range_iff hp hp5 t 1 (by decide)

#print axioms admissible_spectrum_iff
#print axioms admissible_free_spectrum_iff

end WolstenholmeConversePrimePowers.Extension.Ones
