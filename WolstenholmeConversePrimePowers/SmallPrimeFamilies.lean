/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.Witnesses
public import WolstenholmeConversePrimePowers.Kernel

/-!
# Cofactors `2 ≤ m ≤ 140` with a prime `p` below the cofactor, `p = 3` and `p = 2`

The pod's Corollaries T2″ and T2‴ rested on the exhaustive range search (T3) for the
members `n ≤ 2 × 10 ^ 13`. Here every such member is decided directly in the kernel
(`decide +kernel` over `wFast`, as `List.all` tables), so neither corollary depends on T3:

* `t2pp_all_lo/mid/hi` and `t2pp_table`: for `2 ≤ m ≤ 140` and primes `5 ≤ p < m`, `p ∤ m`:
  `p ^ 3 ∤ w m - 1`; if `p ∣ w m - 1` then `m p` fails `(C_1)`; if `p ^ 2 ∣ w m - 1` then
  `m p ^ 2` fails `(C_1)` (62 and 4 candidates).
* `familyT2pp` (**Corollary T2″**): for `2 ≤ m ≤ 140`, primes `5 ≤ p < m` with `p ∤ m` and
  every `k ≥ 1`, `n = m p ^ k` fails `(C_1)`.
* `t2ppp_all`, `t2ppp_table`, `familyT2ppp` (**Corollary T2‴**): for `2 ≤ m ≤ 140` with
  `3 ∤ m` and every `k ≥ 1`, `n = m 3 ^ k` fails `(C_1)`.
* `familyTwo`: for odd `m ≥ 3` and `k ≥ 1`, `n = m 2 ^ k` fails `(C_1)`.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-- `PassesC n r` with `r ≥ 1` implies `PassesC n 1`. -/
theorem passesC_one_of_passesC {n r : ℕ} (hr : 1 ≤ r) (h : PassesC n r) : PassesC n 1 := by
  unfold PassesC at *
  rw [pow_one]
  exact h.of_dvd (dvd_pow_self n (by omega))

theorem mod_eq_one_of_passesC_one {n : ℕ} (hn : 2 ≤ n) (h : PassesC n 1) : w n % n = 1 := by
  unfold PassesC Nat.ModEq at h
  rw [pow_one, Nat.mod_eq_of_lt (by omega : 1 < n)] at h
  exact h

/-! #### The T2″ table as a Boolean computation

The tables are stated as `List.all` computations equal to `true`, so `decide +kernel` only
needs `DecidableEq Bool`; `t2pp_table` turns them back into propositions. -/

/-- The T2″ guard: `5 ≤ p`, `p ∤ m` and `p` prime. -/
def t2ppGuard (m p : ℕ) : Bool := decide (5 ≤ p) && m % p != 0 && decide (Nat.Prime p)

/-- The T2″ check at `(m, p)`, with `v = wFast m - 1`: `p ^ 3 ∤ v`; if `p ∣ v` then
`wFast (m p) ≢ 1 (mod m p)`; if `p ^ 2 ∣ v` then `wFast (m p ^ 2) ≢ 1 (mod m p ^ 2)`. -/
def t2ppOK (m p : ℕ) : Bool :=
  (wFast m - 1) % p ^ 3 != 0 &&
    ((wFast m - 1) % p != 0 || wFast (m * p) % (m * p) != 1) &&
    ((wFast m - 1) % p ^ 2 != 0 || wFast (m * p ^ 2) % (m * p ^ 2) != 1)

/-- Kernel table behind Corollary T2″, `m ≤ 70`. -/
theorem t2pp_all_lo : (List.range 71).all
    (fun m => (List.range m).all (fun p => !t2ppGuard m p || t2ppOK m p)) = true := by
  decide +kernel

/-- Kernel table behind Corollary T2″, `71 ≤ m ≤ 105`. -/
theorem t2pp_all_mid : (List.range' 71 35).all
    (fun m => (List.range m).all (fun p => !t2ppGuard m p || t2ppOK m p)) = true := by
  decide +kernel

/-- Kernel table behind Corollary T2″, `106 ≤ m ≤ 140`. -/
theorem t2pp_all_hi : (List.range' 106 35).all
    (fun m => (List.range m).all (fun p => !t2ppGuard m p || t2ppOK m p)) = true := by
  decide +kernel

theorem t2ppOK_of_table {m p : ℕ} (h140 : m ≤ 140) (hpm : p < m) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpd : ¬ p ∣ m) : t2ppOK m p = true := by
  have hg : t2ppGuard m p = true := by
    have hmod : m % p ≠ 0 := fun h => hpd (Nat.dvd_of_mod_eq_zero h)
    simp [t2ppGuard, hp5, hmod, hp]
  have hrow : (List.range m).all (fun p => !t2ppGuard m p || t2ppOK m p) = true := by
    rcases Nat.lt_or_ge m 71 with h | h
    · exact List.all_eq_true.mp t2pp_all_lo m (List.mem_range.mpr h)
    rcases Nat.lt_or_ge m 106 with h' | h'
    · exact List.all_eq_true.mp t2pp_all_mid m (List.mem_range'_1.mpr ⟨h, by omega⟩)
    · exact List.all_eq_true.mp t2pp_all_hi m (List.mem_range'_1.mpr ⟨h', by omega⟩)
  have hcell : (!t2ppGuard m p || t2ppOK m p) = true :=
    List.all_eq_true.mp hrow p (List.mem_range.mpr hpm)
  rw [hg] at hcell
  simpa using hcell

theorem t2pp_table {m p : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hpm : p < m) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpd : ¬ p ∣ m) :
    ¬ p ^ 3 ∣ w m - 1 ∧ (p ∣ w m - 1 → w (m * p) % (m * p) ≠ 1) ∧
      (p ^ 2 ∣ w m - 1 → w (m * p ^ 2) % (m * p ^ 2) ≠ 1) := by
  have hpos : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpos2 : 1 ≤ m * p ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [w_eq_wFast (by omega : 1 ≤ m), w_eq_wFast hpos, w_eq_wFast hpos2]
  have hok := t2ppOK_of_table h140 hpm hp hp5 hpd
  simp only [t2ppOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hok
  obtain ⟨⟨h3, h1⟩, h2'⟩ := hok
  refine ⟨fun hd => h3 (Nat.mod_eq_zero_of_dvd hd), fun hd => ?_, fun hd => ?_⟩
  · rcases h1 with h | h
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) h
    · exact h
  · rcases h2' with h | h
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) h
    · exact h

/-- **Corollary T2″** (kernel-checked, no range search): for `2 ≤ m ≤ 140`, every prime
`5 ≤ p < m` with `p ∤ m` and every `k ≥ 1`, `n = m p ^ k` fails `(C_1)`. -/
theorem familyT2pp {m p k : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : p < m) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) : ¬ PassesC (m * p ^ k) 1 := by
  intro h
  obtain ⟨h3, h1, h2'⟩ := t2pp_table h2 h140 hpm hp hp5 hpd
  have hdiv := pow_min_dvd_of_passesC hp hp5 h
  rw [one_mul] at hdiv
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · rw [min_eq_left hk3.le] at hdiv
    have hn : 2 ≤ m * p ^ k := by
      have : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
      nlinarith
    have hmod := mod_eq_one_of_passesC_one hn h
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hdiv hmod
      exact h1 hdiv hmod
    · have hk2' : k = 2 := by omega
      subst hk2'
      exact h2' hdiv hmod
  · rw [min_eq_right hk3] at hdiv
    exact h3 hdiv

/-- The T2‴ guard: `5 ≤ m`, `m` odd, `3 ∤ m`. -/
def t2pppGuard (m : ℕ) : Bool := decide (5 ≤ m) && m % 2 == 1 && m % 3 != 0

/-- The T2‴ check at `m`: `wFast (3 m) ≢ 1 (mod 81)` and `wFast (m 3 ^ k) ≢ 1 (mod m 3 ^ k)`
for `k = 1, 2, 3`. -/
def t2pppOK (m : ℕ) : Bool :=
  wFast (3 * m) % 81 != 1 && wFast (m * 3) % (m * 3) != 1 &&
    wFast (m * 9) % (m * 9) != 1 && wFast (m * 27) % (m * 27) != 1

/-- Kernel table behind Corollary T2‴ (odd `m`, `5 ≤ m ≤ 139`, `3 ∤ m`). -/
theorem t2ppp_all : (List.range 141).all (fun m => !t2pppGuard m || t2pppOK m) = true := by
  decide +kernel

theorem t2ppp_table (m : ℕ) (h141 : m < 141) (h5 : 5 ≤ m) (hodd : m % 2 = 1)
    (h3 : m % 3 ≠ 0) :
    wFast (3 * m) % 81 ≠ 1 ∧ wFast (m * 3) % (m * 3) ≠ 1 ∧ wFast (m * 9) % (m * 9) ≠ 1 ∧
      wFast (m * 27) % (m * 27) ≠ 1 := by
  have hg : t2pppGuard m = true := by
    simp [t2pppGuard, h5, hodd, h3]
  have hcell : (!t2pppGuard m || t2pppOK m) = true :=
    List.all_eq_true.mp t2ppp_all m (List.mem_range.mpr h141)
  rw [hg] at hcell
  have hok : t2pppOK m = true := by simpa using hcell
  simp only [t2pppOK, Bool.and_eq_true, bne_iff_ne] at hok
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hok
  exact ⟨a, b, c, d⟩

/-- **Corollary T2‴** (kernel-checked, no range search): for `2 ≤ m ≤ 140` with `3 ∤ m` and
every `k ≥ 1`, `n = m 3 ^ k` fails `(C_1)`. -/
theorem familyT2ppp {m k : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (h3 : ¬ 3 ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * 3 ^ k) 1 := by
  rcases Nat.even_or_odd m with he | ho
  · exact not_passesC_one_of_even_mul (by omega) he Nat.prime_three (by norm_num) hk
  have hm5 : 5 ≤ m := by
    rcases ho with ⟨c, hc⟩
    omega
  have hodd : m % 2 = 1 := Nat.odd_iff.mp ho
  have h3' : m % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hpos : ∀ c, 1 ≤ c → 1 ≤ m * c := fun c hc => Nat.one_le_iff_ne_zero.mpr (by
    have : 0 < m * c := Nat.mul_pos (by omega) hc
    omega)
  obtain ⟨t81, t1, t2, t3⟩ := t2ppp_table m (by omega) hm5 hodd h3'
  rw [← w_eq_wFast (by omega : 1 ≤ 3 * m)] at t81
  rw [← w_eq_wFast (hpos 3 (by norm_num))] at t1
  rw [← w_eq_wFast (hpos 9 (by norm_num))] at t2
  rw [← w_eq_wFast (hpos 27 (by norm_num))] at t3
  intro h
  have hn : 2 ≤ m * 3 ^ k := by
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · have hmod := mod_eq_one_of_passesC_one hn h
    interval_cases k
    · exact t1 (by simpa using hmod)
    · exact t2 (by simpa using hmod)
    · exact t3 (by simpa using hmod)
  · unfold PassesC at h
    rw [pow_one] at h
    have h81 : w (m * 3 ^ k) ≡ 1 [MOD 81] := h.of_dvd (Dvd.dvd.mul_left (by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num]
      exact pow_dvd_pow 3 hk4) m)
    have hC3 : w (m * 3 ^ k) ≡ w (3 * m) [MOD 81] :=
      (w_mul_three_pow_modEq m (by omega)).of_dvd (by norm_num)
    have := hC3.symm.trans h81
    unfold Nat.ModEq at this
    exact t81 (by simpa using this)

/-- **`p = 2`:** for odd `m ≥ 3` and `k ≥ 1`, `n = m 2 ^ k` fails `(C_1)`. -/
theorem familyTwo {m k : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hk : 1 ≤ k) :
    ¬ PassesC (m * 2 ^ k) 1 := by
  rw [mul_comm]
  exact not_passesC_one_two_pow_mul hodd hm hk

end WolstenholmeConversePrimePowers
