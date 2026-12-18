/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import WolstenholmeConversePrimePowers.Families
public import WolstenholmeConversePrimePowers.Kernel
public import WolstenholmeConversePrimePowers.Pocklington

/-!
# Small primes for cofactors from 141 through 250

For an odd prime `p`, a putative solution forces `p ^ min k e ∣ w m - 1`,
where `e = 2` at three and `e = 3` otherwise. The table excludes divisibility
by `p ^ e`. It checks the remaining exponents only when divisibility permits
them. Each surviving candidate is rejected modulo a prime dividing `m`,
using the verified Lucas evaluator. The exponent in the theorem is unbounded.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

/-- A prime divisor of `m` at which `w (m * t)` fails the required congruence. -/
def smallWitness (m t : ℕ) : Bool :=
  (List.range (m + 1)).any fun q =>
    m % q == 0 && tdPrime q && lucasMod q (2 * (m * t) - 1) (m * t - 1) != 1

theorem smallWitness_sound {m t : ℕ} (ht : smallWitness m t = true) :
    ¬ PassesC (m * t) 1 := by
  intro hc
  simp only [smallWitness, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne] at ht
  obtain ⟨q, -, ⟨hd, hq⟩, hres⟩ := ht
  have hp := tdPrime_sound hq
  rw [lucasMod_eq hp] at hres
  unfold PassesC at hc
  rw [pow_one] at hc
  have h := hc.of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) t)
  unfold Nat.ModEq w at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  exact hres h

/-- Precision available after all prime factors `p` have been removed. -/
def smallPrecision (p : ℕ) : ℕ := if p = 3 then 2 else 3

theorem smallDivisor {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : PassesC (m * p ^ k) 1) :
    p ^ min k (smallPrecision p) ∣ w m - 1 := by
  by_cases h3 : p = 3
  · subst p
    rw [show smallPrecision 3 = 2 by rfl]
    unfold PassesC at hc
    rw [pow_one] at hc
    have h₁ : w (m * 3 ^ k) ≡ 1 [MOD 3 ^ min k 2] :=
      hc.of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 3 (min_le_left k 2)) m)
    have h₂ : w (m * 3 ^ k) ≡ w m [MOD 3 ^ min k 2] :=
      (w_mul_three_pow_modEq_nine m k).of_dvd
        (show 3 ^ min k 2 ∣ 3 ^ 2 from pow_dvd_pow 3 (min_le_right k 2))
    exact (modEq_one_iff_dvd_sub_one (w_pos m)).mp (h₂.symm.trans h₁)
  · have hp5 : 5 ≤ p := by
      have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      omega
    simpa only [one_mul, smallPrecision, ite_eq_right h3] using pow_min_dvd_of_passesC hp hp5 hc

/-- Test divisibility first, so that primality and Lucas tests are sparse. -/
def smallCheck (m d p : ℕ) : Bool :=
  d % p != 0 || m % p == 0 || decide (¬ p.Prime) ||
    (d % (p ^ smallPrecision p) != 0 && smallWitness m p &&
      (d % (p ^ 2) != 0 || smallWitness m (p ^ 2)))

def smallRow (m : ℕ) : Bool :=
  (List.range' 3 (m - 3)).all (smallCheck m (wFast m - 1))

/-- The arithmetic verification is independent of the range where it is used. -/
theorem smallCheck_sound {m p k : ℕ} (hcell : smallCheck m (wFast m - 1) p = true)
    (hm : 1 ≤ m) (hp : p.Prime) (hp3 : 3 ≤ p) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 := by
  intro hc
  have hdiv := smallDivisor hp hp3 hc
  rw [w_eq_wFast hm] at hdiv
  have he : 2 ≤ smallPrecision p ∧ smallPrecision p ≤ 3 := by
    unfold smallPrecision
    split <;> omega
  have hd : p ∣ wFast m - 1 :=
    (dvd_pow_self p (by omega : min k (smallPrecision p) ≠ 0)).trans hdiv
  simp only [smallCheck, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq] at hcell
  rcases hcell with ((h | h) | h) | ⟨⟨hcut, h1⟩, h2⟩
  · exact h (Nat.mod_eq_zero_of_dvd hd)
  · exact hpd (Nat.dvd_of_mod_eq_zero h)
  · exact h hp
  have hlt : k < smallPrecision p := by
    by_contra! hge
    rw [min_eq_right hge] at hdiv
    exact hcut (Nat.mod_eq_zero_of_dvd hdiv)
  rw [min_eq_left hlt.le] at hdiv
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · rw [pow_one] at hc
    exact smallWitness_sound h1 hc
  · rcases h2 with h2 | h2
    · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
    · exact smallWitness_sound h2 hc

theorem smallRow_sound {m p k : ℕ} (hrow : smallRow m = true)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpm : p < m) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 := by
  unfold smallRow at hrow
  have hcell := List.all_eq_true.mp hrow p (List.mem_range'_1.mpr ⟨hp3, by omega⟩)
  exact smallCheck_sound hcell (by omega) hp hp3 hpd hk

/-- The 110 consecutive cofactors, including both endpoints. -/
theorem smallTable : (List.range' 141 110).all smallRow = true := by
  decide +kernel

/-- The small-prime branch, including two and three, at every positive exponent. -/
theorem smallPrime {m p k : ℕ} (hlo : 141 ≤ m) (hhi : m ≤ 250)
    (hp : p.Prime) (hpm : p < m) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 := by
  by_cases h2 : p = 2
  · subst p
    have ho : Odd m := Nat.odd_iff.mpr (by omega)
    rw [mul_comm]
    exact not_passesC_one_two_pow_mul ho (by omega) hk
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hrow := List.all_eq_true.mp smallTable m (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
    exact smallRow_sound hrow hp hp3 hpm hpd hk

/-- The odd-prime branch above three, in the order of Hughes's `familyT2pp` arguments. -/
theorem smallFive {m p k : ℕ} (hlo : 141 ≤ m) (hhi : m ≤ 250)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p < m) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 := by
  have hrow := List.all_eq_true.mp smallTable m (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
  exact smallRow_sound hrow hp (by omega) hpm hpd hk

/-- The branch at three, in the order of Hughes's `familyT2ppp` arguments. -/
theorem smallThree {m k : ℕ} (hlo : 141 ≤ m) (hhi : m ≤ 250) (h3 : ¬ 3 ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * 3 ^ k) 1 :=
  smallPrime hlo hhi Nat.prime_three (by omega) h3 hk

end WolstenholmeConversePrimePowers.Extension
