module

public import Extension.Triple
public import Extension.Spectrum

/-!
The ternary cubic formula for words of zeros and ones. A positive shift gives
one extra contribution of 9, independent of how far the word is shifted.
-/

@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Ones

/-- A word ends in a one, so scaling it by 3 contributes the factor 1 + 9.
Further powers of 3 preserve that residue by Lemma C3. -/
private theorem ternary_shift (ds : List ℕ) (k : ℕ) :
    (w (value 3 ds * 3^(k+1)) : ZMod (3^3)) =
      w (value 3 ds) * jet (3 : ZMod (3^3)) 0 1 := by
  have hv := value_pos 3 ds
  have h := triple (value 3 ds)
  rw [← two_mul_w (show 1 ≤ 3 * value 3 ds by omega), ← two_mul_w hv, mul_assoc] at h
  have he := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 27 2) h
  have hs : w (value 3 ds * 3^(k+1)) ≡ w (3 * value 3 ds) [MOD 27] :=
    (w_mul_three_pow_modEq _ (by omega : 1 ≤ k+1)).of_dvd (by decide)
  have hc : (w (value 3 ds * 3^(k+1)) : ZMod (3^3)) =
      ↑(w (value 3 ds) * (1 + 9 * value 3 ds)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hs.trans he)
  rw [hc, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  have h2 := shift2 3 ds
  simp only [Nat.cast_ofNat] at h2
  unfold jet
  linear_combination h2

/-- Adjoining the low one after a positive shift. -/
private theorem ternary_step (ds : List ℕ) (d : ℕ) :
    (w (value 3 ds * 3^(d+1) + 1) : ZMod (3^3)) =
      2 * (w (value 3 ds) * jet (3 : ZMod (3^3)) 0 1) *
        (1 + (value 3 ds : ZMod (3^3)) * 3^(d+1) -
          ((value 3 ds : ZMod (3^3)) * 3^(d+1))^2) := by
  have hd : 3^3 ∣ (value 3 ds * 3^(d+1))^3 := pow_dvd_pow_of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : d+1 ≠ 0)) _) _
  have hx : (↑(value 3 ds * 3^(d+1)) : ZMod (3^3))^3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hd
  have hr := congrArg (fun x : ℕ => (x : ZMod (3^3)))
    (succ_mul_w_succ (m := value 3 ds * 3^(d+1))
      (Nat.mul_pos (value_pos 3 ds) (pow_pos (by decide) _)))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hr hx
  rw [ternary_shift ds d] at hr
  exact bump hr hx

/-- Each gap requires one positive shift of the remaining word.
In the top digit these corrections simply add. -/
private theorem ternary_base (ds : List ℕ) :
    (w (value 3 ds) : ZMod (3^3)) =
      2^ds.length * jet (3 : ZMod (3^3)) (adj ds)
        ((two ds : ZMod (3^3)) - adj ds + (adj ds).choose 2 + ds.length) := by
  have h := nilpotent 3
  simp only [Nat.cast_ofNat] at h
  induction ds with
  | nil => simp [value, w_one, jet, two, adj]
  | cons d ds ih =>
    rw [value, ternary_step ds d, ih, mul_assoc ((2 : ZMod (3^3))^ds.length),
      jet_mul h, List.length_cons, pow_succ _ ds.length]
    match d with
    | 0 =>
      have hs := shift 3 ds
      simp only [Nat.cast_ofNat] at hs
      rw [Nat.zero_add, pow_one, hs, jet_one h]
      simp only [adj, near, two, show (adj ds + 1).choose 2 = adj ds + (adj ds).choose 2 from by
          simpa using Nat.choose_succ_succ' (adj ds) 1, Nat.cast_add, Nat.cast_one]
      rw [mul_assoc (2 : ZMod (3^3)), mul_assoc ((2 : ZMod (3^3))^ds.length), jet_mul h]
      ring_nf
    | 1 =>
      have hs := shift2 3 ds
      simp only [Nat.cast_ofNat] at hs
      rw [show (1:ℕ)+1=2 from rfl, hs, jet_two h]
      simp only [adj, near, two, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_assoc (2 : ZMod (3^3)), mul_assoc ((2 : ZMod (3^3))^ds.length), jet_mul h]
      ring_nf
    | d+2 =>
      rw [show d + 2 + 1 = d + 3 from rfl, pow_add, h]
      simp [two, adj, near]
      ring_nf

/-- At fixed length and shift the ternary correction translates every
pair-count residue by the same amount, including the empty list of gaps. -/
theorem ternary_formula (ds : List ℕ) (k : ℕ) :
    (w (value 3 ds * 3^k) : ZMod (3^3)) =
      spectrumValue 3 ds.length (adj ds) (two ds) +
        (2 : ZMod (3^3))^ds.length * 9 * ↑(ds.length + if k = 0 then 0 else 1 : ℕ) := by
  have h := nilpotent 3
  simp only [Nat.cast_ofNat] at h
  cases k with
  | zero =>
    rw [pow_zero, mul_one, ternary_base ds]
    simp only [spectrumValue, jet, Nat.cast_ofNat, ite_true, Nat.add_zero]
    ring
  | succ k =>
    rw [ternary_shift ds k, ternary_base ds, mul_assoc, jet_mul h]
    simp only [spectrumValue, jet, Nat.cast_ofNat, Nat.succ_ne_zero, ite_false,
      Nat.cast_add, Nat.cast_one]
    ring

#print axioms ternary_formula
end WolstenholmeConversePrimePowers.Extension.Ones
