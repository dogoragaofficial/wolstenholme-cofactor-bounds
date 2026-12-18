module

public import Extension.Seed
public import Extension.WordBridge
public import Extension.TernarySpectrum

/-! Start with the sharp cubic spectrum, then fill one digit at a time. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Weight

open Nat
variable {p t y E : ℕ}

def budget (p E : ℕ) := 3*(p-1)/2+(E-3)*(p-1)

theorem initial_cube (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) : CubicSeed p k (3*(p-1)/2) := by
  intro z hz
  have he := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨ds,ht,hw⟩ := (Ones.odd_cubic_spectrum_iff hp hp3 (3*(p-1)/2) k).mpr
    (by omega) z hz
  obtain ⟨d,hx⟩ := word_of_value hp hp3 ds k
  rw [ht] at hx
  exact ⟨d,_,hx,hw⟩

/-- At every precision from three on, half of one stage can be saved.
The strict inequality guarantees arbitrarily large reduced cofactors. -/
theorem improved (hp : p.Prime) (hp3 : 3 ≤ p) (he : 3 ≤ E)
    (ht : budget p E ≤ t) (hy : y ≡ 2^t [MOD p]) (k N : ℕ) :
    ∃ ds : List ℕ, ds.length = t ∧ (budget p E < t → N < Ones.value p ds) ∧
      w (Ones.value p ds * p^k) ≡ y [MOD p^E] := by
  obtain ⟨d,x,hx,hN,hw⟩ := seeded_coverage hp hp3 (initial_cube hp hp3 k) he ht hy (N*p^k)
  obtain ⟨ds,hlen,rfl,-⟩ := hx.value
  exact ⟨ds,hlen,fun h => Nat.lt_of_mul_lt_mul_right (hN h),hw⟩

#print axioms initial_cube
#print axioms improved
end WolstenholmeConversePrimePowers.Extension.Weight
