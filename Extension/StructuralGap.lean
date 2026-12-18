module

public import Extension.StructuralBlocks
public import WolstenholmeConversePrimePowers.PrimePowers

/-!
Prime-power precision for a whole family of separated cofactors.  The cut parameter d
keeps only the p-powers Jacobsthal's congruence actually needs.  No numerical search or
assumption about Wolstenholme primes is used.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

open Nat

/-- Uniform truncation, including the loss of one power at p = 3. -/
theorem w_truncate {p d k e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hdk : d ≤ k)
    (he : e + (if p = 3 then 1 else 0) ≤ 3 * (d + 1)) (m : ℕ) :
    w (m * p ^ k) ≡ w (m * p ^ d) [MOD p ^ e] := by
  induction k, hdk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine Nat.ModEq.trans ?_ ih
    by_cases h3 : p = 3
    · subst p
      simp only [ite_true] at he
      have h := lemmaA_three (a := k + 1) (n := m * 3 ^ (k + 1)) (by omega)
        (dvd_mul_left _ _)
      rw [mul_pow_succ_div (by decide : 0 < 3)] at h
      exact h.of_dvd (pow_dvd_pow _ (by omega))
    · have hp5 : 5 ≤ p := by
        have h4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hp : (4 : ℕ).Prime) (by decide)
        omega
      have h := lemmaA hp hp5 (a := k + 1) (n := m * p ^ (k + 1)) (by omega)
        (dvd_mul_left _ _)
      rw [mul_pow_succ_div hp.pos] at h
      exact h.of_dvd (pow_dvd_pow _ (by omega))

theorem centralBinom_truncate {p d k e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hdk : d ≤ k)
    (he : e + (if p = 3 then 1 else 0) ≤ 3 * (d + 1)) (m : ℕ) :
    centralBinom (m * p ^ k) ≡ centralBinom (m * p ^ d) [MOD p ^ e] := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.ModEq.refl]
  rw [← two_mul_w (Nat.mul_pos hm (pow_pos hp.pos _)),
    ← two_mul_w (Nat.mul_pos hm (pow_pos hp.pos _))]
  exact (w_truncate hp hp3 hdk he m).mul_left 2

/-- Splitting a cofactor into an arbitrary upper block and a lower block of at most
l+1 digits, with at least e−1 zeros between them. The equality is local at p. -/
theorem centralBinom_two_blocks {p d k e a b g l : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdk : d ≤ k) (he : e + (if p = 3 then 1 else 0) ≤ 3 * (d + 1))
    (hb : b < p ^ (l + 1)) (hg : l + e ≤ g) :
    centralBinom ((a * p ^ g + b) * p ^ k) ≡
      centralBinom (a * p ^ d) * centralBinom (b * p ^ d) [MOD p ^ e] := by
  apply (centralBinom_truncate hp hp3 hdk he (a * p ^ g + b)).trans
  rw [add_mul, mul_assoc a, ← pow_add]
  have hx : p ^ (l + d + e) ∣ a * p ^ (g + d) :=
    (pow_dvd_pow p (by omega : l + d + e ≤ g + d)).mul_left a
  have hb' : b * p ^ d < p ^ (l + d + 1) := by
    rw [show l + d + 1 = l + 1 + d by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hb (pow_pos hp.pos d)
  exact (centralBinom_blocks hp hx hb').trans
    ((centralBinom_truncate hp hp3 (Nat.le_add_left d g) he a).mul_right _)

/-- A necessary local condition for every exponent r. Both g and k may be
unbounded. Only the two reduced blocks occur on the right. -/
theorem passesC_two_blocks {p d k e a b g l r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdk : d ≤ k) (he : e + (if p = 3 then 1 else 0) ≤ 3 * (d + 1))
    (hb : b < p ^ (l + 1)) (hg : l + e ≤ g) (hkr : e ≤ k * r)
    (hm : 0 < a * p ^ g + b) (h : PassesC ((a * p ^ g + b) * p ^ k) r) :
    centralBinom (a * p ^ d) * centralBinom (b * p ^ d) ≡ 2 [MOD p ^ e] := by
  have hd : p ^ e ∣ ((a * p ^ g + b) * p ^ k) ^ r := by
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow p hkr).mul_left _
  have hw := (Nat.ModEq.of_dvd hd h).mul_left 2
  rw [two_mul_w (Nat.mul_pos hm (pow_pos hp.pos _)), mul_one] at hw
  exact (centralBinom_two_blocks hp hp3 hdk he hb hg).symm.trans hw

/-- In particular, a fixed nonzero integer bounds the possible primes for
each pair of positive blocks. -/
theorem two_blocks_dvd {p k e a b g l r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : e ≤ 3) (ha : 0 < a) (hb0 : 0 < b) (hb : b < p ^ (l + 1))
    (hg : l + e ≤ g) (hkr : e ≤ k * r)
    (h : PassesC ((a * p ^ g + b) * p ^ k) r) :
    p ^ e ∣ 2 * w a * w b - 1 := by
  have ht := passesC_two_blocks hp (by omega) (d := 0) (by omega)
    (by simp [show p ≠ 3 by omega, he]) hb hg hkr (by omega) h
  rw [pow_zero, mul_one, mul_one, ← two_mul_w ha, ← two_mul_w hb0,
    show 2 * w a * (2 * w b) = 2 * (2 * w a * w b) by ring] at ht
  have hc : Nat.Coprime (p ^ e) 2 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_left _
  have ho : 2 * w a * w b ≡ 1 [MOD p ^ e] :=
    Nat.ModEq.cancel_left_of_coprime hc (by simpa only [mul_one] using ht)
  exact ho.symm.dvd'

/-- Odd, unbounded cofactors, with no carry or Lucas obstruction at 5. -/
theorem not_passesC_five_square {k g r : ℕ} (hg : 2 ≤ g) (hkr : 2 ≤ k * r) :
    ¬ PassesC ((2 * 5 ^ g + 1) * 5 ^ k) r := by
  intro h
  have hd := two_blocks_dvd (p := 5) (e := 2) (l := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hg hkr h
  exact absurd hd (by decide)

/-- The family already passes the local test modulo 25. It fails modulo 125. -/
theorem five_cube_residue {k g : ℕ} (hg : 5 ≤ g) :
    w ((26 * 5 ^ g + 31) * 5 ^ k) ≡ 76 [MOD 125] := by
  have h := centralBinom_two_blocks (p := 5) (d := 0) (e := 3) (k := k)
    (l := 2) (a := 26) (b := 31) (by decide) (by decide) (by omega)
    (by decide) (by decide) hg
  rw [pow_zero, mul_one, mul_one, ← two_mul_w (show 0 < (26 * 5 ^ g + 31) * 5 ^ k by positivity)] at h
  apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 125 2 by decide)
  apply h.trans
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by decide),
    Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem not_passesC_five_cube {k g r : ℕ} (hg : 5 ≤ g) (hkr : 3 ≤ k * r) :
    ¬ PassesC ((26 * 5 ^ g + 31) * 5 ^ k) r := by
  intro h
  have hd : 5 ^ 3 ∣ ((26 * 5 ^ g + 31) * 5 ^ k) ^ r := by
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow 5 hkr).mul_left _
  have hw : 76 ≡ 1 [MOD 125] :=
    (five_cube_residue hg).symm.trans (Nat.ModEq.of_dvd hd h)
  exact absurd hw (by decide)

#print axioms passesC_two_blocks
#print axioms two_blocks_dvd
#print axioms not_passesC_five_square
#print axioms five_cube_residue
#print axioms not_passesC_five_cube

end WolstenholmeConversePrimePowers.Extension
