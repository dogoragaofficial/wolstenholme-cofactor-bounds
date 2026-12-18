/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Families
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Div
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prefilter exhaustiveness for the bounded `(C_1)` search (Lemma 44)

Formalizes the mathematical core of Lemma 44 (`lem:prefilter`) in pure-kernel Lean 4:

* `rad n = ∏ p ∈ n.primeFactors, p`: the squarefree radical of `n` (`rad_dvd_self`).
* `odd_of_passesC_one_composite`: no even composite `n ≥ 2` passes `(C_1)` (combining
  `w_mod_four_ne_one` on powers of `2` and `not_passesC_one_two_pow_mul` on `2 ^ j * o`).
* `digits_two_mul_lt_of_not_dvd_choose`, `choose_two_mul_modEq_digits`, and
  `w_modEq_one_iff_digits`: for any odd prime `p` and `n ≥ 1`, `w n ≡ 1 [MOD p]` holds if and
  only if base-`p` addition `n + n` has no carries (`2 * d < p` for every digit
  `d ∈ Nat.digits p n`) and `∏_{d ∈ digits_p(n)} C(2d, d) ≡ 2 [MOD p]`.
* `w_modEq_one_rad_iff`: `w n ≡ 1 [MOD rad n]` iff `w n ≡ 1 [MOD p]` for every prime `p ∣ n`.
* `prefilter_exhaustiveness`: every composite solution `n ≥ 2` to `(C_1)` is odd, satisfies
  `w n ≡ 1 [MOD rad n]` and the base-`p` Kummer/Lucas digit condition at every prime `p ∣ n`,
  and appears in both search partitions (largest-prime Route 1 with Branch L `2 * m < p` and
  `w m ≡ 1 [MOD p]` or Branch S `p ^ 2 ≤ n`; smallest-prime Route 2 with `q ^ 2 ≤ n`, `q`-rough
  cofactor `m'`, and `q ^ 3 ≤ n ∨ m'.Prime`).
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-- The radical `rad n = ∏_{p ∣ n} p`, the product of the distinct prime factors of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `rad n` divides `n` for every `n : ℕ`. -/
theorem rad_dvd_self (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

/-- No even composite passes `(C_1)`: every composite `n ≥ 2` satisfying `PassesC n 1` is odd. -/
theorem odd_of_passesC_one_composite {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hc1 : PassesC n 1) : Odd n := by
  obtain ⟨j, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using ho
  · exfalso
    rcases Nat.lt_or_ge o 3 with ho3 | ho3
    · have ho1 : o = 1 := by
        rcases ho with ⟨c, hc⟩
        omega
      subst ho1
      rw [mul_one] at hn hcomp hc1
      have hj2 : 2 ≤ j := by
        by_contra hlt
        have hj1 : j = 1 := by omega
        subst hj1
        exact hcomp (by simpa using Nat.prime_two)
      have h4 : 4 ∣ 2 ^ j := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact pow_dvd_pow 2 hj2
      unfold PassesC at hc1
      rw [pow_one] at hc1
      have hmod := hc1.of_dvd h4
      unfold Nat.ModEq at hmod
      exact w_mod_four_ne_one hn (by omega)
    · exact not_passesC_one_two_pow_mul ho ho3 (by omega) hc1

/-- Kummer's no-carry condition for central binomial coefficients: if a prime `p` does not divide
`C(2n, n)`, then every base-`p` digit `d` of `n` satisfies `2 * d < p`. -/
theorem digits_two_mul_lt_of_not_dvd_choose {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ¬ p ∣ Nat.choose (2 * n) n → ∀ d ∈ Nat.digits p n, 2 * d < p := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnd
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [Nat.digits_zero]
      intro d hd
      simp at hd
    · have hmod : n % p < p := Nat.mod_lt n hp.pos
      have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := p)
      have h2d : 2 * (n % p) < p := by
        by_contra hge
        have hge' : p ≤ 2 * (n % p) := by omega
        have heq : 2 * n = p * (2 * (n / p) + 1) + (2 * (n % p) - p) := by
          calc 2 * n = 2 * (p * (n / p) + n % p) := by rw [hdm]
            _ = p * (2 * (n / p)) + 2 * (n % p) := by ring
            _ = p * (2 * (n / p)) + (p + (2 * (n % p) - p)) := by omega
            _ = p * (2 * (n / p) + 1) + (2 * (n % p) - p) := by ring
        have h2mod : (2 * n) % p = 2 * (n % p) - p := by
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hcz : Nat.choose ((2 * n) % p) (n % p) = 0 := by
          rw [h2mod]
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [hcz, zero_mul] at hL
        have h0 : Nat.choose (2 * n) n % p = 0 := by
          unfold Nat.ModEq at hL
          rw [Nat.zero_mod] at hL
          exact hL
        exact hnd (Nat.dvd_of_mod_eq_zero h0)
      have heq : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
        calc 2 * n = 2 * (p * (n / p) + n % p) := by rw [hdm]
          _ = p * (2 * (n / p)) + 2 * (n % p) := by ring
      have h2mod : (2 * n) % p = 2 * (n % p) := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h2d]
      have h2div : (2 * n) / p = 2 * (n / p) := by
        have hdm2 : p * ((2 * n) / p) + 2 * (n % p) = p * (2 * (n / p)) + 2 * (n % p) := by
          calc p * ((2 * n) / p) + 2 * (n % p)
              = p * ((2 * n) / p) + (2 * n) % p := by rw [h2mod]
            _ = 2 * n := Nat.div_add_mod (2 * n) p
            _ = p * (2 * (n / p)) + 2 * (n % p) := heq
        exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel hdm2)
      rw [h2mod, h2div] at hL
      have hqnd : ¬ p ∣ Nat.choose (2 * (n / p)) (n / p) := by
        intro hq
        have h0 : Nat.choose (2 * (n % p)) (n % p) * Nat.choose (2 * (n / p)) (n / p) ≡ 0 [MOD p] := by
          rw [Nat.ModEq, Nat.zero_mod]
          exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hq _)
        have h0' := hL.trans h0
        unfold Nat.ModEq at h0'
        rw [Nat.zero_mod] at h0'
        exact hnd (Nat.dvd_of_mod_eq_zero h0')
      have hqlt : n / p < n := Nat.div_lt_self hnpos hp.one_lt
      have hqdig := ih (n / p) hqlt hqnd
      rw [Nat.digits_def' hp.one_lt hnpos]
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact h2d
      · exact hqdig d hd'

/-- Under the no-carry condition `∀ d ∈ Nat.digits p n, 2 * d < p`, Lucas's theorem evaluates
`C(2n, n) mod p` as `∏_{d ∈ digits_p(n)} C(2d, d) mod p`. -/
theorem choose_two_mul_modEq_digits {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, (∀ d ∈ Nat.digits p n, 2 * d < p) →
      Nat.choose (2 * n) n ≡ ((Nat.digits p n).map fun d => Nat.choose (2 * d) d).prod [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hdig
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [Nat.digits_zero]
      simp only [mul_zero, Nat.choose_self, List.map_nil, List.prod_nil]
      rfl
    · rw [Nat.digits_def' hp.one_lt hnpos] at hdig ⊢
      have h2d : 2 * (n % p) < p := hdig (n % p) List.mem_cons_self
      have hqdig : ∀ d ∈ Nat.digits p (n / p), 2 * d < p :=
        fun d hd => hdig d (List.mem_cons_of_mem _ hd)
      have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have heq : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
        calc 2 * n = 2 * (p * (n / p) + n % p) := by rw [hdm]
          _ = p * (2 * (n / p)) + 2 * (n % p) := by ring
      have h2mod : (2 * n) % p = 2 * (n % p) := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h2d]
      have h2div : (2 * n) / p = 2 * (n / p) := by
        have hdm2 : p * ((2 * n) / p) + 2 * (n % p) = p * (2 * (n / p)) + 2 * (n % p) := by
          calc p * ((2 * n) / p) + 2 * (n % p)
              = p * ((2 * n) / p) + (2 * n) % p := by rw [h2mod]
            _ = 2 * n := Nat.div_add_mod (2 * n) p
            _ = p * (2 * (n / p)) + 2 * (n % p) := heq
        exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel hdm2)
      have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := p)
      rw [h2mod, h2div] at hL
      have hih := ih (n / p) (Nat.div_lt_self hnpos hp.one_lt) hqdig
      simp only [List.map_cons, List.prod_cons]
      exact hL.trans (Nat.ModEq.mul_left _ hih)

/-- Exact Kummer–Lucas prefilter criterion for any odd prime `p` and `n ≥ 1`:
`w n ≡ 1 [MOD p]` iff base-`p` addition `n + n` has no carries (`2 * d < p` for every digit `d`)
and `∏_{d ∈ digits_p(n)} C(2d, d) ≡ 2 [MOD p]`. -/
theorem w_modEq_one_iff_digits {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    w n ≡ 1 [MOD p] ↔
      (∀ d ∈ Nat.digits p n, 2 * d < p) ∧
        ((Nat.digits p n).map fun d => Nat.choose (2 * d) d).prod ≡ 2 [MOD p] := by
  have h2w : 2 * w n = Nat.choose (2 * n) n := by
    rw [two_mul_w hn, Nat.centralBinom_eq_two_mul_choose]
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  constructor
  · intro hw
    have hc : Nat.choose (2 * n) n ≡ 2 [MOD p] := by
      rw [← h2w]
      simpa [mul_one] using Nat.ModEq.mul_left 2 hw
    have hnd : ¬ p ∣ Nat.choose (2 * n) n := by
      intro hd
      have h0 : Nat.choose (2 * n) n % p = 0 := Nat.mod_eq_zero_of_dvd hd
      unfold Nat.ModEq at hc
      rw [h0, Nat.mod_eq_of_lt (by omega : 2 < p)] at hc
      omega
    have hdig := digits_two_mul_lt_of_not_dvd_choose hp n hnd
    have hprod := choose_two_mul_modEq_digits hp n hdig
    exact ⟨hdig, hprod.symm.trans hc⟩
  · rintro ⟨hdig, hprod⟩
    have hc : Nat.choose (2 * n) n ≡ 2 [MOD p] :=
      (choose_two_mul_modEq_digits hp n hdig).trans hprod
    have hmul : 2 * w n ≡ 2 * 1 [MOD p] := by
      rw [h2w, mul_one]
      exact hc
    have hcop : Nat.Coprime p 2 :=
      (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact Nat.ModEq.cancel_left_of_coprime hcop hmul

/-- For every `n ≥ 1`, `w n ≡ 1 [MOD rad n]` holds iff `w n ≡ 1 [MOD p]` for every prime
`p ∣ n`. -/
theorem w_modEq_one_rad_iff {n : ℕ} (hn : 1 ≤ n) :
    w n ≡ 1 [MOD rad n] ↔ ∀ p, p.Prime → p ∣ n → w n ≡ 1 [MOD p] := by
  constructor
  · intro h p hp hpn
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
    exact h.of_dvd (Finset.dvd_prod_of_mem _ hmem)
  · intro h
    rw [modEq_one_iff_dvd_sub_one (w_pos n)]
    unfold rad
    have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ w n - 1) →
        (∏ p ∈ s, p) ∣ w n - 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hps hds
        rw [Finset.prod_insert ha]
        have haP : a.Prime := hps a (Finset.mem_insert_self a s)
        have hsP : ∀ p ∈ s, p.Prime := fun p hp => hps p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (by rw [heq]; exact hp))
        exact hcop.mul_dvd_of_dvd_of_dvd (hds a (Finset.mem_insert_self a s))
          (ih hsP fun p hp => hds p (Finset.mem_insert_of_mem hp))
    refine hprod n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_
    intro p hp
    exact (modEq_one_iff_dvd_sub_one (w_pos n)).mp
      (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))

/-- **Prefilter exhaustiveness (Lemma 44)**: every composite solution `n ≥ 2` to `(C_1)`
is odd, satisfies `w n ≡ 1 [MOD rad n]`, satisfies the base-`p` Kummer/Lucas no-carry digit
condition for every prime `p ∣ n`, and appears in both search partitions:
* Route 1 (largest prime): `n = p * m` with `p ≥ 3` prime, `m ≥ 3` odd and `p`-smooth, where
  either `2 * m < p ∧ w m ≡ 1 [MOD p]` (Branch L) or `p ^ 2 ≤ n` (Branch S);
* Route 2 (smallest prime): `n = q * m'` with `q ≥ 3` prime, `q ^ 2 ≤ n`, `m' ≥ 3` odd and
  `q`-rough, where either `q ^ 3 ≤ n` or `m'` is prime. -/
theorem prefilter_exhaustiveness {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime) (hc1 : PassesC n 1) :
    Odd n ∧
    w n ≡ 1 [MOD rad n] ∧
    (∀ p, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p n, 2 * d < p) ∧
      ((Nat.digits p n).map fun d => Nat.choose (2 * d) d).prod ≡ 2 [MOD p]) ∧
    (∃ p m, p.Prime ∧ 3 ≤ p ∧ Odd m ∧ 3 ≤ m ∧ n = p * m ∧
      (∀ r, r.Prime → r ∣ m → r ≤ p) ∧
      ((2 * m < p ∧ w m ≡ 1 [MOD p]) ∨ p ^ 2 ≤ n)) ∧
    (∃ q m', q.Prime ∧ 3 ≤ q ∧ Odd m' ∧ 3 ≤ m' ∧ n = q * m' ∧ q ^ 2 ≤ n ∧
      (∀ r, r.Prime → r ∣ m' → q ≤ r) ∧
      (q ^ 3 ≤ n ∨ m'.Prime)) := by
  have hodd : Odd n := odd_of_passesC_one_composite hn hcomp hc1
  have hc1' : w n ≡ 1 [MOD n] := by
    unfold PassesC at hc1
    rwa [pow_one] at hc1
  have hrad : w n ≡ 1 [MOD rad n] := hc1'.of_dvd (rad_dvd_self n)
  have hdig : ∀ p, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p n, 2 * d < p) ∧
      ((Nat.digits p n).map fun d => Nat.choose (2 * d) d).prod ≡ 2 [MOD p] := by
    intro p hp hpn
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpn
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hpn)
    exact (w_modEq_one_iff_digits hp hp2 (by omega)).mp (hc1'.of_dvd hpn)
  have hne : n.primeFactors.Nonempty := by
    refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n,
      by omega⟩⟩
  refine ⟨hodd, hrad, hdig, ?_, ?_⟩
  · -- Route 1: largest prime factor `p = max' n.primeFactors`
    let p := n.primeFactors.max' hne
    have hpmem : p ∈ n.primeFactors := Finset.max'_mem n.primeFactors hne
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpn
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hpn)
    have hp3 : 3 ≤ p := by
      have := hpP.two_le
      omega
    obtain ⟨m, hm_eq⟩ := hpn
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | hm_od
      · exfalso
        exact Nat.not_even_iff_odd.mpr hodd ⟨p * k, by rw [hm_eq, hk]; ring⟩
      · exact hm_od
    have hm3 : 3 ≤ m := by
      rcases hm_odd with ⟨c, hc⟩
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exfalso
        have hm1 : m = 1 := by omega
        rw [hm1, mul_one] at hm_eq
        exact hcomp (by rw [hm_eq]; exact hpP)
      · omega
    have hsmooth : ∀ r, r.Prime → r ∣ m → r ≤ p := by
      intro r hr hrm
      have hrn : r ∣ n := by
        rw [hm_eq]
        exact Dvd.dvd.mul_left hrm p
      exact Finset.le_max' n.primeFactors r (Nat.mem_primeFactors.mpr ⟨hr, hrn, by omega⟩)
    refine ⟨p, m, hpP, hp3, hm_odd, hm3, hm_eq, hsmooth, ?_⟩
    rcases Nat.lt_or_ge m p with hmp | hpm
    · left
      have hp5 : 5 ≤ p := by
        have hp4 : p ≠ 4 := fun h4 => by
          rw [h4] at hpP
          exact absurd hpP (by norm_num)
        omega
      have hwp : w (m * p) ≡ 1 [MOD p ^ 1] := by
        rw [pow_one, mul_comm m p, ← hm_eq]
        exact hc1'.of_dvd (by rw [hm_eq]; exact dvd_mul_right p m)
      have hd : p ∣ w m - 1 := by
        have hB := (lemmaB hpP hp5 (m := m) (r := 1) (by norm_num)).mp hwp
        rwa [pow_one] at hB
      have h2m : 2 * m < p := two_mul_lt_of_dvd_w_sub_one hpP hp2 hmp hd
      have hwm : w m ≡ 1 [MOD p] := (modEq_one_iff_dvd_sub_one (w_pos m)).mpr hd
      exact ⟨h2m, hwm⟩
    · right
      rw [sq, hm_eq]
      exact Nat.mul_le_mul_left p hpm
  · -- Route 2: smallest prime factor `q = min' n.primeFactors`
    let q := n.primeFactors.min' hne
    have hqmem : q ∈ n.primeFactors := Finset.min'_mem n.primeFactors hne
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqn
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hqn)
    have hq3 : 3 ≤ q := by
      have := hqP.two_le
      omega
    obtain ⟨m', hm'_eq⟩ := hqn
    have hm'_odd : Odd m' := by
      rcases Nat.even_or_odd m' with ⟨k, hk⟩ | hm'_od
      · exfalso
        exact Nat.not_even_iff_odd.mpr hodd ⟨q * k, by rw [hm'_eq, hk]; ring⟩
      · exact hm'_od
    have hm'3 : 3 ≤ m' := by
      rcases hm'_odd with ⟨c, hc⟩
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exfalso
        have hm'1 : m' = 1 := by omega
        rw [hm'1, mul_one] at hm'_eq
        exact hcomp (by rw [hm'_eq]; exact hqP)
      · omega
    have hrough : ∀ r, r.Prime → r ∣ m' → q ≤ r := by
      intro r hr hrm'
      have hrn : r ∣ n := by
        rw [hm'_eq]
        exact Dvd.dvd.mul_left hrm' q
      exact Finset.min'_le n.primeFactors r (Nat.mem_primeFactors.mpr ⟨hr, hrn, by omega⟩)
    have hqsq : q ^ 2 ≤ n := by
      have hrP : m'.minFac.Prime := Nat.minFac_prime (by omega)
      have hrm' : m'.minFac ∣ m' := Nat.minFac_dvd m'
      have hqr : q ≤ m'.minFac := hrough m'.minFac hrP hrm'
      have hrm'_le : m'.minFac ≤ m' := Nat.le_of_dvd (by omega) hrm'
      rw [sq, hm'_eq]
      exact Nat.mul_le_mul_left q (hqr.trans hrm'_le)
    refine ⟨q, m', hqP, hq3, hm'_odd, hm'3, hm'_eq, hqsq, hrough, ?_⟩
    by_cases hm'P : m'.Prime
    · exact Or.inr hm'P
    · left
      have hrP : m'.minFac.Prime := Nat.minFac_prime (by omega)
      have hrm' : m'.minFac ∣ m' := Nat.minFac_dvd m'
      have hqr : q ≤ m'.minFac := hrough m'.minFac hrP hrm'
      have hrsq : m'.minFac ^ 2 ≤ m' := Nat.minFac_sq_le_self (by omega) hm'P
      have hq2m' : q ^ 2 ≤ m' := (Nat.pow_le_pow_left hqr 2).trans hrsq
      calc q ^ 3 = q * q ^ 2 := by ring
        _ ≤ q * m' := Nat.mul_le_mul_left q hq2m'
        _ = n := hm'_eq.symm

end WolstenholmeConversePrimePowers
