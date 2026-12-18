/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Basic

/-!
# Verified kernel evaluators for `w n`

`decide +kernel` evaluates closed `Nat` terms in the Lean kernel, whose `Nat` literals are
GMP-backed. To keep the recursion depth logarithmic, products are computed by binary
splitting with a structural fuel argument:

* `prodTree fuel a len = ∏_{i < len} (a + i)` (`prodTree_eq`, any fuel; fuel `64` suffices
  for every length below `2 ^ 64`).
* `prodTreeMod M fuel a len = (∏_{i < len} (a + i)) % M` (`prodTreeMod_eq`).
* `wFast n = prodTree 64 (n + 1) (n - 1) / prodTree 64 1 (n - 1)` equals `w n` for `n ≥ 1`
  (`w_eq_wFast`).
* `not_w_modEq_one_of_prodTreeMod` and `w_modEq_one_of_prodTreeMod` read `w p mod M` off the
  two residues `∏_{1 ≤ k < n} k mod M` and `∏_{1 ≤ k < n} (n + k) mod M`;
  `w_modEq_one_of_residues` and `not_w_modEq_one_of_residues` do the same from residues
  computed once modulo a multiple of `M`.

The fall-back branch at fuel `0` is a specification, never reached by the evaluations made
in this library (each uses fuel `64`).
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

open Finset

/-- `∏_{i < len} (a + i)` by binary splitting. -/
def prodTree : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => ∏ i ∈ range len, (a + i)
  | fuel + 1, a, len =>
    if len ≤ 1 then (if len = 0 then 1 else a)
    else prodTree fuel a (len / 2) * prodTree fuel (a + len / 2) (len - len / 2)

theorem prodTree_eq (fuel a len : ℕ) : prodTree fuel a len = ∏ i ∈ range len, (a + i) := by
  induction fuel generalizing a len with
  | zero => rfl
  | succ fuel ih =>
    simp only [prodTree]
    split_ifs with h1 h0
    · subst h0
      simp
    · have : len = 1 := by omega
      subst this
      simp
    · rw [ih, ih]
      conv_rhs => rw [show len = len / 2 + (len - len / 2) by omega, Finset.prod_range_add]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => by ring)

/-- `(∏_{i < len} (a + i)) % M` by binary splitting, reducing modulo `M` at every node. -/
def prodTreeMod (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => (∏ i ∈ range len, (a + i)) % M
  | fuel + 1, a, len =>
    if len ≤ 1 then (if len = 0 then 1 % M else a % M)
    else (prodTreeMod M fuel a (len / 2) * prodTreeMod M fuel (a + len / 2) (len - len / 2)) % M

theorem prodTreeMod_eq (M fuel a len : ℕ) :
    prodTreeMod M fuel a len = (∏ i ∈ range len, (a + i)) % M := by
  induction fuel generalizing a len with
  | zero => rfl
  | succ fuel ih =>
    simp only [prodTreeMod]
    split_ifs with h1 h0
    · subst h0
      simp
    · have : len = 1 := by omega
      subst this
      simp
    · rw [ih, ih, ← Nat.mul_mod]
      conv_rhs => rw [show len = len / 2 + (len - len / 2) by omega, Finset.prod_range_add]
      congr 2
      exact Finset.prod_congr rfl (fun i _ => by ring)

/-- The product formula with both sides as `range` products:
`w n * ∏_{i < n - 1} (1 + i) = ∏_{i < n - 1} (n + 1 + i)` for `n ≥ 1`. -/
theorem w_mul_prod_range {n : ℕ} (hn : 1 ≤ n) :
    w n * ∏ i ∈ range (n - 1), (1 + i) = ∏ i ∈ range (n - 1), (n + 1 + i) := by
  have h := w_mul_prod hn
  rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range] at h
  rw [h]
  exact Finset.prod_congr rfl (fun i _ => by ring)

/-- Fast evaluator of `w n`. -/
def wFast (n : ℕ) : ℕ := prodTree 64 (n + 1) (n - 1) / prodTree 64 1 (n - 1)

theorem w_eq_wFast {n : ℕ} (hn : 1 ≤ n) : w n = wFast n := by
  unfold wFast
  rw [prodTree_eq, prodTree_eq, ← w_mul_prod_range hn, Nat.mul_div_cancel]
  exact Finset.prod_pos (fun i _ => by omega)

/-- If the two product residues differ modulo `M`, then `w n ≢ 1 (mod M)`. -/
theorem not_w_modEq_one_of_prodTreeMod {n M : ℕ} (hn : 1 ≤ n)
    (h : prodTreeMod M 64 1 (n - 1) ≠ prodTreeMod M 64 (n + 1) (n - 1)) :
    ¬ w n ≡ 1 [MOD M] := by
  intro hw
  apply h
  rw [prodTreeMod_eq, prodTreeMod_eq, ← w_mul_prod_range hn]
  have := Nat.ModEq.mul_right (∏ i ∈ range (n - 1), (1 + i)) hw
  rw [one_mul] at this
  exact this.symm

/-- If the two product residues agree modulo `M` and `∏_{1 ≤ k < n} k` is prime to `M`, then
`w n ≡ 1 (mod M)`. -/
theorem w_modEq_one_of_prodTreeMod {n M : ℕ} (hn : 1 ≤ n)
    (hcop : Nat.Coprime (∏ i ∈ range (n - 1), (1 + i)) M)
    (h : prodTreeMod M 64 1 (n - 1) = prodTreeMod M 64 (n + 1) (n - 1)) :
    w n ≡ 1 [MOD M] := by
  rw [prodTreeMod_eq, prodTreeMod_eq, ← w_mul_prod_range hn] at h
  have h' : w n * ∏ i ∈ range (n - 1), (1 + i) ≡ 1 * ∏ i ∈ range (n - 1), (1 + i) [MOD M] := by
    rw [one_mul]
    exact h.symm
  exact Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hcop) h'

/-- Reducing a residue modulo a divisor: `prodTreeMod M … % M' = prodTreeMod M' …` for `M' ∣ M`. -/
theorem prodTreeMod_mod_of_dvd {M M' : ℕ} (hM : M' ∣ M) (fuel a len : ℕ) :
    prodTreeMod M fuel a len % M' = prodTreeMod M' fuel a len := by
  rw [prodTreeMod_eq, prodTreeMod_eq, Nat.mod_mod_of_dvd _ hM]

/-- `w n ≡ 1 (mod M')` from the two product residues `c1, c2` modulo a multiple `M` of `M'`. -/
theorem w_modEq_one_of_residues {n M M' c1 c2 : ℕ} (hn : 1 ≤ n) (hM : M' ∣ M)
    (hcop : Nat.Coprime (∏ i ∈ range (n - 1), (1 + i)) M')
    (h1 : prodTreeMod M 64 1 (n - 1) = c1) (h2 : prodTreeMod M 64 (n + 1) (n - 1) = c2)
    (h : c1 % M' = c2 % M') : w n ≡ 1 [MOD M'] := by
  apply w_modEq_one_of_prodTreeMod hn hcop
  rw [← prodTreeMod_mod_of_dvd hM, h1, ← prodTreeMod_mod_of_dvd hM, h2]
  exact h

/-- `w n ≢ 1 (mod M)` from two distinct product residues `c1 ≠ c2` modulo `M`. -/
theorem not_w_modEq_one_of_residues {n M c1 c2 : ℕ} (hn : 1 ≤ n)
    (h1 : prodTreeMod M 64 1 (n - 1) = c1) (h2 : prodTreeMod M 64 (n + 1) (n - 1) = c2)
    (h : c1 ≠ c2) : ¬ w n ≡ 1 [MOD M] := by
  apply not_w_modEq_one_of_prodTreeMod hn
  rw [h1, h2]
  exact h

/-- Splitting a residue product at `l1`: `[a, a + l1 + l2) = [a, a + l1) ∪ [a + l1, a + l1 + l2)`. -/
theorem prodTreeMod_append (M fuel a l1 l2 : ℕ) :
    prodTreeMod M fuel a (l1 + l2) =
      prodTreeMod M fuel a l1 * prodTreeMod M fuel (a + l1) l2 % M := by
  rw [prodTreeMod_eq, prodTreeMod_eq, prodTreeMod_eq, Finset.prod_range_add, Nat.mul_mod]
  simp only [add_assoc]

/-- One step of a chunked residue computation, with every index and value a literal-checkable
hypothesis: from the residue `s` of `[a, a + l1)` and the residue `r` of the next chunk
`[a2, a2 + l2)` (`a2 = a + l1`), the residue of `[a, a + L)` (`L = l1 + l2`) is `s r mod M`. -/
theorem prodTreeMod_step {M a l1 l2 a2 L s r t : ℕ} (ha2 : a + l1 = a2) (hL : l1 + l2 = L)
    (hs : prodTreeMod M 64 a l1 = s) (hr : prodTreeMod M 64 a2 l2 = r) (ht : s * r % M = t) :
    prodTreeMod M 64 a L = t := by
  subst ha2 hL
  rw [prodTreeMod_append, hs, hr, ht]

end WolstenholmeConversePrimePowers
