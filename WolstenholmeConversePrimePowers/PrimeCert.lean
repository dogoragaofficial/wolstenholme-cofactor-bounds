/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Kernel
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic.NormNum.Prime

/-!
# The Wolstenholme prime `16843`, kernel-checked

For `p = 16843`: `w p ≡ 1 (mod p ^ 4)` and `w p ≢ 1 (mod p ^ 5)` (`p = 2124679` is in
`PrimeCertLarge`).
Both facts are read off the two residues `∏_{1 ≤ k < p} k` and `∏_{1 ≤ k < p} (p + k)`
modulo `p ^ 5`, each computed once in the kernel by binary splitting (`prodTreeMod`), with
the product formula `w p * ∏ k = ∏ (p + k)` and `gcd((p - 1)!, p) = 1`.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

open Finset

theorem prod_range_one_add_eq_factorial (n : ℕ) : ∏ i ∈ range n, (1 + i) = n.factorial := by
  rw [← Finset.prod_range_add_one_eq_factorial]
  exact Finset.prod_congr rfl (fun i _ => by ring)

theorem coprime_prod_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.Coprime (∏ i ∈ range (p - 1), (1 + i)) (p ^ e) := by
  rw [prod_range_one_add_eq_factorial]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
  have := hp.one_lt
  omega

theorem prime_16843 : Nat.Prime 16843 := by norm_num

/-- The two product residues for `p = 16843` modulo `p ^ 5`:
`∏_{1 ≤ k < p} k mod p ^ 5` (kernel evaluation by binary splitting). -/
theorem res1_16843 : prodTreeMod (16843 ^ 5) 64 1 (16843 - 1) =
    522521531550420813011 := by
  decide +kernel

/-- `∏_{1 ≤ k < p} (p + k) mod p ^ 5` for `p = 16843`. -/
theorem res2_16843 : prodTreeMod (16843 ^ 5) 64 (16843 + 1) (16843 - 1) =
    255092756000738918088 := by
  decide +kernel

/-- `16843` is a Wolstenholme prime: `w 16843 ≡ 1 (mod 16843 ^ 4)`. -/
theorem w_16843_modEq_one_pow_four : w 16843 ≡ 1 [MOD 16843 ^ 4] :=
  w_modEq_one_of_residues (by norm_num) (pow_dvd_pow 16843 (by norm_num))
    (coprime_prod_prime_pow prime_16843 4) res1_16843 res2_16843 (by norm_num)

/-- `w 16843 ≢ 1 (mod 16843 ^ 5)`. -/
theorem not_w_16843_modEq_one_pow_five : ¬ w 16843 ≡ 1 [MOD 16843 ^ 5] :=
  not_w_modEq_one_of_residues (by norm_num) res1_16843 res2_16843 (by norm_num)

end WolstenholmeConversePrimePowers
