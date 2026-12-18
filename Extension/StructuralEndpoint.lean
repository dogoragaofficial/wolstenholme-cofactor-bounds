module

public import WolstenholmeConversePrimePowers.PrimePowers
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Central binomial coefficients near a prime-power midpoint

Let B(j) = C(2j,j). If 2(m+t)+1 is a power of p, then
16^t B(m) = (-1)^(m+t) B(t) in the field of p elements. This gives
an obstruction for m p^k at every positive exponent, independent of
the size of the prime power defining the midpoint.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

open Nat

/-- Pascal's identity and divisibility in row p^b give alternating signs
throughout row p^b - 1. -/
theorem endpoint_pascal {p b j : ℕ} (hp : p.Prime) (hj : j < p ^ b) :
    ((p ^ b - 1).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd := hp.dvd_choose_pow (Nat.succ_ne_zero j) hj.ne
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hrow : (p ^ b).choose (j + 1) =
        (p ^ b - 1).choose j + (p ^ b - 1).choose (j + 1) := by
      rw [← Nat.choose_succ_succ', Nat.sub_add_cancel (by omega : 1 ≤ p ^ b)]
    rw [hrow, Nat.cast_add, ih (by omega)] at hz
    rw [pow_succ]
    linear_combination hz

private theorem endpoint_rec (p n : ℕ) :
    ((n : ZMod p) + 1) * (centralBinom (n + 1) : ZMod p) =
      2 * (2 * (n : ZMod p) + 1) * (centralBinom n : ZMod p) := by
  have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  exact h

/-- Reflection around any midpoint satisfying 2(m+t)+1 = 0 modulo p.
Only the step indices 1 through t need to be invertible. -/
theorem centralBinom_reflection {p m t : ℕ} (hp : p.Prime) (ht : t < p)
    (hd : p ∣ 2 * (m + t) + 1) :
    (centralBinom t : ZMod p) * centralBinom (m + t) =
      (16 : ZMod p) ^ t * centralBinom m := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    have hint := ih (m := m + 1) (by omega)
      (by rw [show m + 1 + t = m + (t + 1) by omega]; exact hd)
    rw [show m + 1 + t = m + (t + 1) by omega] at hint
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    have hstep : (2 * (t : ZMod p) + 1) * (centralBinom (m + 1) : ZMod p) =
        8 * ((t : ZMod p) + 1) * (centralBinom m : ZMod p) := by
      linear_combination -2 * endpoint_rec p m +
        ((centralBinom (m + 1) : ZMod p) - 4 * (centralBinom m : ZMod p)) * hz
    have hne : (t : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) ht
    apply mul_left_cancel₀ hne
    rw [pow_succ]
    linear_combination (centralBinom (m + (t + 1)) : ZMod p) * endpoint_rec p t +
      (2 * (2 * (t : ZMod p) + 1)) * hint + (2 * (16 : ZMod p) ^ t) * hstep

/-- Signed reflection at the midpoint of row p^b - 1. -/
theorem centralBinom_endpoint {p b m t : ℕ} (hp : p.Prime) (ht : t < p)
    (he : 2 * (m + t) + 1 = p ^ b) :
    (16 : ZMod p) ^ t * centralBinom m =
      (-1 : ZMod p) ^ (m + t) * centralBinom t := by
  by_cases hb : b = 0
  · rw [hb, pow_zero] at he
    simp [show m = 0 by omega, show t = 0 by omega]
  have hd : p ∣ 2 * (m + t) + 1 := he.symm ▸ dvd_pow_self p hb
  rw [← centralBinom_reflection hp ht hd, Nat.centralBinom_eq_two_mul_choose (m + t),
    show 2 * (m + t) = p ^ b - 1 by omega, endpoint_pascal hp (by omega : m + t < p ^ b),
    mul_comm]

private theorem endpoint_low_digit {p n : ℕ} (hp : p.Prime) (hn : 2 * (n % p) < p) :
    (centralBinom n : ZMod p) =
      (centralBinom (n % p) : ZMod p) * centralBinom (n / p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n+n) (k := n)
  have hadd : n % p + n % p < p := by omega
  rw [Nat.add_mod n n p, Nat.mod_eq_of_lt hadd, Nat.add_div_eq_of_add_mod_lt hadd] at hl
  rw [← Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using hl

private theorem endpoint_low_carry {p n : ℕ} (hp : p.Prime) (hn : p ≤ 2 * (n % p)) :
    (centralBinom n : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n+n) (k := n)
  have hlt : (n+n) % p < n % p := by
    have hnp := Nat.mod_lt n hp.pos
    rw [Nat.add_mod n n p, Nat.mod_eq_sub_mod (by omega : p ≤ n % p + n % p),
      Nat.mod_eq_of_lt (by omega : n % p + n % p - p < p)]
    omega
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at hl
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, ZMod.natCast_eq_zero_iff]
  exact Nat.modEq_zero_iff_dvd.mp hl

/-- In a complementary digit pair the sum is either the midpoint of the
digit interval or that midpoint plus p. In the latter case both digits carry. -/
private theorem endpoint_digit_cases {p m t : ℕ} (hp : p.Prime)
    (hd : p ∣ 2 * (m + t) + 1) :
    2 * (m % p + t % p) + 1 = p ∨ (p ≤ 2 * (m % p) ∧ p ≤ 2 * (t % p)) := by
  have hmod := ((Nat.mod_modEq m p).add (Nat.mod_modEq t p)).mul_left 2
  have hd' := Nat.modEq_zero_iff_dvd.mp ((hmod.add_right 1).trans hd.modEq_zero_nat)
  obtain ⟨j, hj⟩ := hd'
  have hm := Nat.mod_lt m hp.pos
  have ht := Nat.mod_lt t hp.pos
  have hj4 : j < 4 := Nat.lt_of_mul_lt_mul_left (by omega : p * j < p * 4)
  interval_cases j <;> omega

/-- Reflection for every deficit 0 ≤ t ≤ (p^b−1)/2. Carrying digits
annihilate both sides. Otherwise the low and high identities multiply. -/
theorem centralBinom_endpoint_all {p b m t : ℕ} (hp : p.Prime)
    (he : 2 * (m + t) + 1 = p ^ b) :
    (16 : ZMod p) ^ t * centralBinom m =
      (-1 : ZMod p) ^ (m + t) * centralBinom t := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction b generalizing m t with
  | zero =>
    rw [pow_zero] at he
    simp [show m = 0 by omega, show t = 0 by omega]
  | succ b ih =>
    have hd : p ∣ 2 * (m + t) + 1 := by rw [he]; exact dvd_pow_self p (by omega)
    rcases endpoint_digit_cases hp hd with hlow | ⟨hm, ht⟩
    · have hsum : m + t = p * (m / p + t / p) + (m % p + t % p) := by
        have hm := Nat.div_add_mod m p
        have ht := Nat.div_add_mod t p
        rw [mul_add]
        omega
      have hhigh : 2 * (m / p + t / p) + 1 = p ^ b := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [← pow_succ', ← he]
        calc
          _ = p * (2 * (m / p + t / p)) + (2 * (m % p + t % p) + 1) := by rw [hlow]; ring
          _ = 2 * (m + t) + 1 := by rw [hsum]; ring
      have hl := centralBinom_endpoint (b := 1) hp (Nat.mod_lt t hp.pos)
        (by rwa [pow_one] : 2 * (m % p + t % p) + 1 = p ^ 1)
      have hh := ih hhigh
      have h16 : (16 : ZMod p) ^ t =
          (16 : ZMod p) ^ (t % p) * (16 : ZMod p) ^ (t / p) := by
        calc
          _ = (16 : ZMod p) ^ (t % p + p * (t / p)) := by rw [Nat.mod_add_div]
          _ = _ := by rw [pow_add, pow_mul, ZMod.pow_card]
      have hsign : (-1 : ZMod p) ^ (m + t) =
          (-1 : ZMod p) ^ (m / p + t / p) * (-1 : ZMod p) ^ (m % p + t % p) := by
        rw [hsum, pow_add, pow_mul, ZMod.pow_card]
      rw [h16, hsign, endpoint_low_digit (n := m) hp (by omega),
        endpoint_low_digit (n := t) hp (by omega)]
      calc
        _ = ((16 : ZMod p) ^ (t % p) * centralBinom (m % p)) *
            ((16 : ZMod p) ^ (t / p) * centralBinom (m / p)) := by ring
        _ = _ := by rw [hl, hh]; ring
    · rw [endpoint_low_carry hp hm, endpoint_low_carry hp ht, mul_zero, mul_zero]

/-- A solution forces an explicit signed congruence involving only the deficit
and the parity of the midpoint. -/
theorem endpoint_obstruction {p m b t k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : t < p)
    (he : 2 * (m + t) + 1 = p ^ b) (hc : PassesC (m * p ^ k) r) :
    (16 : ZMod p) ^ t * 2 = (-1 : ZMod p) ^ (m + t) * centralBinom t := by
  have hd : p ∣ (m * p ^ k) ^ r :=
    ((dvd_pow_self p (by omega : k ≠ 0)).mul_left m).trans (dvd_pow_self _ (by omega))
  have hw : w m ≡ 1 [MOD p] :=
    ((w_mul_pow_modEq_cube hp hp5 m k).symm.of_dvd (dvd_pow_self p (by decide : 3 ≠ 0))).trans
      (Nat.ModEq.of_dvd hd hc)
  have hB : (centralBinom m : ZMod p) = 2 := by
    rw [← two_mul_w hm, Nat.cast_mul, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hw]
    norm_num
  rw [← centralBinom_endpoint hp ht he, hB]

/-- The unrestricted congruence uses Lucas to strip p^k and so includes p = 3. -/
theorem endpoint_obstruction_all {p m b t k r : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (he : 2 * (m + t) + 1 = p ^ b) (hc : PassesC (m * p ^ k) r) :
    (16 : ZMod p) ^ t * 2 = (-1 : ZMod p) ^ (m + t) * centralBinom t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ (m * p ^ k) ^ r :=
    ((dvd_pow_self p (by omega : k ≠ 0)).mul_left m).trans (dvd_pow_self _ (by omega))
  have hw := (Nat.ModEq.of_dvd hd hc).mul_left 2
  rw [two_mul_w (Nat.mul_pos hm (pow_pos hp.pos k)), mul_one, Nat.centralBinom_eq_two_mul_choose,
    mul_comm m (p ^ k), mul_left_comm 2 (p ^ k)] at hw
  have hB : centralBinom m ≡ 2 [MOD p] :=
    (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := k)
      (a := 2 * m) (b := m)).symm.trans hw
  rw [← centralBinom_endpoint_all hp he, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hB, Nat.cast_ofNat]

/-- Eliminating the sign gives a fixed integer divisible by every possible p,
independent of b, k and r, without restricting p relative to t. -/
theorem endpoint_dvd_all {p m b t k r : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (he : 2 * (m + t) + 1 = p ^ b) (hc : PassesC (m * p ^ k) r) :
    p ∣ 4 * 256 ^ t - centralBinom t ^ 2 := by
  have hs := congrArg (fun z : ZMod p => z ^ 2) (endpoint_obstruction_all hp hm hk hr he hc)
  have hsq (z : ZMod p) (s : ℕ) : (z ^ s) ^ 2 = (z ^ 2) ^ s := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm s 2]
  rw [mul_pow, mul_pow, hsq 16 t, hsq (-1) (m + t), neg_sq, one_pow, one_pow, one_mul] at hs
  suffices hh : centralBinom t ^ 2 ≡ 4 * 256 ^ t [MOD p] from hh.dvd'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← hs]
  norm_num [mul_comm]

/-- The specialization for a one-digit deficit and p ≥ 5. -/
theorem endpoint_dvd {p m b t k r : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r) (_ht : t < p)
    (he : 2 * (m + t) + 1 = p ^ b) (hc : PassesC (m * p ^ k) r) :
    p ∣ 4 * 256 ^ t - centralBinom t ^ 2 :=
  endpoint_dvd_all hp hm hk hr he hc

/-- Midpoint cofactors, for arbitrary positive exponents. -/
theorem not_passesC_endpoint_zero {p m b k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r) (he : 2 * m + 1 = p ^ b) :
    ¬ PassesC (m * p ^ k) r := by
  intro hc
  have h3 : p ∣ 3 := by
    simpa using endpoint_dvd (t := 0) hp hp5 hm hk hr hp.pos he hc
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h3

/-- At deficit one the unsigned test leaves 5 and 17. Midpoint parity
eliminates 17 too. The prime 5 really can pass when m = b = k = 1. -/
theorem not_passesC_endpoint_one {p m b k r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r) (he : 2 * m + 3 = p ^ b) :
    ¬ PassesC (m * p ^ k) r := by
  intro hc
  have he' : 2 * (m + 1) + 1 = p ^ b := by omega
  have hd : p ∣ 2 * 2 * 3 * 5 * 17 := by
    simpa [show centralBinom 1 = 2 by decide] using
      endpoint_dvd (t := 1) hp (by omega) hm hk hr (by omega) he' hc
  have small : ∀ a : ℕ, 0 < a → a < p → ¬ p ∣ a :=
    fun _ ha hap => Nat.not_dvd_of_pos_of_lt ha hap
  simp only [hp.dvd_mul, small 2 (by decide) (by omega), small 3 (by decide) (by omega),
    small 5 (by decide) (by omega), false_or] at hd
  have hp17 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp hd
  subst p
  have h4 := (show (17 : ℕ) ≡ 1 [MOD 4] by decide).pow b
  rw [one_pow, ← he'] at h4
  unfold Nat.ModEq at h4
  have hev : Even (m + 1) := by rw [Nat.even_iff]; omega
  have hs := endpoint_obstruction hp (by decide) hm hk hr (by decide : 1 < 17) he' hc
  rw [hev.neg_one_pow, show centralBinom 1 = 2 by decide] at hs
  exact (by decide : ¬ (16 : ZMod 17) ^ 1 * 2 = 1 * ((2 : ℕ) : ZMod 17)) hs

#print axioms centralBinom_endpoint
#print axioms centralBinom_endpoint_all
#print axioms endpoint_obstruction
#print axioms endpoint_obstruction_all
#print axioms endpoint_dvd
#print axioms endpoint_dvd_all
#print axioms not_passesC_endpoint_zero
#print axioms not_passesC_endpoint_one

end WolstenholmeConversePrimePowers.Extension
