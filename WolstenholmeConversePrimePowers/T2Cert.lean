/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.T2Data
public import WolstenholmeConversePrimePowers.Kernel
public import WolstenholmeConversePrimePowers.Witnesses

/-!
# Target T2's two finite inputs, proved in the kernel

For every `2 ≤ m ≤ 140`:

* `noLargeSqFactor_le_140`: no prime `p > 2 m` has `p ^ 2 ∣ w m - 1`;
* `step5_le_140`: among the primes `p > 2 m` dividing `w m - 1`, only `(m, p) = (29, 937)`
  has `w (m p) ≡ 1 (mod m)`.

Both are read off `t2Table`, the factorization of `w m - 1`, checked by `decide +kernel`:

1. every certificate of `pockCerts` passes Pocklington's criterion (`pockCerts_ok`), so
   every listed factor is prime (`isCertPrime_sound`);
2. for each row (`t2Table_ok`): the factors multiply to `wFast m - 1 = w m - 1`, each is
   certified prime, and each factor `q > 2 m` has `q ^ 2 ∤ w m - 1` and passes `candOK`:
   `m` is even (then `w (m q)` is even), or `(m, q)` is `(29, 937)` or `(9, 37)` (the latter
   by Lemma C3 and `w 37 ≡ 7 (mod 9)`), or some prime `r ∣ m` has `w (m q) ≢ 1 (mod r)`,
   evaluated digit by digit with Lucas's theorem (`lucasMod`).

A prime dividing `w m - 1` is one of the listed factors (`mem_of_prime_dvd_fprod`), which
gives both statements.

Also `not_w_mul_pow_modEq_cube_mul`: `w (2 · 5 ^ 2) ≢ w 2 (mod 5 ^ 6)`, so chaining Lemma A
from `m p ^ k` down to `m` holds modulo `p ^ 3` (Lemma C) and not modulo `p ^ (3 k)` in
general.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-! ### The Pocklington certificates -/

/-- The certified numbers. -/
def pockPrimes : List ℕ := pockCerts.map Prod.fst

theorem pockCerts0_ok : pockCerts0.all (certOK pockPrimes) = true := by decide +kernel
theorem pockCerts1_ok : pockCerts1.all (certOK pockPrimes) = true := by decide +kernel
theorem pockCerts2_ok : pockCerts2.all (certOK pockPrimes) = true := by decide +kernel
theorem pockCerts3_ok : pockCerts3.all (certOK pockPrimes) = true := by decide +kernel
theorem pockCerts4_ok : pockCerts4.all (certOK pockPrimes) = true := by decide +kernel
theorem pockCerts5_ok : pockCerts5.all (certOK pockPrimes) = true := by decide +kernel
theorem pockCerts6_ok : pockCerts6.all (certOK pockPrimes) = true := by decide +kernel

theorem pockCerts_ok : pockCerts.all (certOK (pockCerts.map Prod.fst)) = true := by
  change pockCerts.all (certOK pockPrimes) = true
  have e : pockCerts =
      pockCerts0 ++ pockCerts1 ++ pockCerts2 ++ pockCerts3 ++ pockCerts4 ++ pockCerts5 ++
        pockCerts6 := rfl
  rw [e]
  simp only [List.all_append, pockCerts0_ok, pockCerts1_ok, pockCerts2_ok, pockCerts3_ok,
    pockCerts4_ok, pockCerts5_ok, pockCerts6_ok, Bool.and_self]

/-- `q` is certified prime: a Pocklington-certified number or prime by trial division. -/
def isCertPrime (q : ℕ) : Bool := pockPrimes.contains q || tdPrime q

theorem isCertPrime_sound {q : ℕ} (h : isCertPrime q = true) : q.Prime := by
  simp only [isCertPrime, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact certs_sound pockCerts_ok c hc
  · exact tdPrime_sound h

/-! ### The factor table -/

/-- The prime divisors of `m` (trial division). -/
def primeDivs (m : ℕ) : List ℕ := (List.range (m + 1)).filter fun r => m % r == 0 && tdPrime r

/-- Step 5 for one candidate `(m, q)`: `w (m q) ≢ 1 (mod m)` is witnessed by parity, by one
of the two named cases, or by Lucas's theorem modulo a prime `r ∣ m`. -/
def candOK (m q : ℕ) : Bool :=
  m % 2 == 0 || (m == 29 && q == 937) || (m == 9 && q == 37) ||
    (primeDivs m).any fun r => lucasMod r (2 * (m * q) - 1) (m * q - 1) != 1

/-- One row of `t2Table`. -/
def rowOK (m : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  fprod fs == wFast m - 1 &&
    fs.all fun x => isCertPrime x.1 &&
      (decide (x.1 ≤ 2 * m) || ((wFast m - 1) % (x.1 * x.1) != 0 && candOK m x.1))

theorem t2Table_keys : t2Table.map Prod.fst = List.range' 2 139 := by decide +kernel

theorem t2Table_ok : t2Table.all (fun r => rowOK r.1 r.2) = true := by decide +kernel

theorem row_of_le {m : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) :
    ∃ fs, fprod fs = w m - 1 ∧ (∀ x ∈ fs, x.1.Prime) ∧
      ∀ x ∈ fs, 2 * m < x.1 → (w m - 1) % (x.1 * x.1) ≠ 0 ∧ candOK m x.1 = true := by
  have hmem : m ∈ t2Table.map Prod.fst := by
    rw [t2Table_keys, List.mem_range'_1]
    omega
  obtain ⟨⟨m', fs⟩, hfs, hm'⟩ := List.mem_map.mp hmem
  simp only at hm'
  subst hm'
  have hrow := List.all_eq_true.mp t2Table_ok _ hfs
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at hrow
  obtain ⟨hprod, hall⟩ := hrow
  have hw : w m' - 1 = wFast m' - 1 := by rw [w_eq_wFast (by omega)]
  refine ⟨fs, by rw [hprod, hw], fun x hx => isCertPrime_sound (hall x hx).1, ?_⟩
  intro x hx hlt
  rcases (hall x hx).2 with hle | ⟨hnd, hc⟩
  · omega
  · exact ⟨by rw [hw]; exact hnd, hc⟩

/-! ### The two finite inputs of target T2 -/

/-- For `2 ≤ m ≤ 140`, no prime `p > 2 m` has `p ^ 2 ∣ w m - 1`. -/
theorem noLargeSqFactor_le_140 {m : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) : NoLargeSqFactor m := by
  intro p hp hmp hsq
  obtain ⟨fs, hprod, hfsP, hbig⟩ := row_of_le h2 h140
  obtain ⟨x, hx, rfl⟩ := mem_of_prime_dvd_fprod hp hfsP
    (by rw [hprod]; exact (dvd_pow_self p two_ne_zero).trans hsq)
  exact (hbig x hx hmp).1 (Nat.mod_eq_zero_of_dvd (by rw [← sq]; exact hsq))

/-- For `2 ≤ m ≤ 140` and a prime `p > 2 m` dividing `w m - 1`, `w (m p) ≡ 1 (mod m)` only
for `(m, p) = (29, 937)`. -/
theorem step5_le_140 {m p : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hp : p.Prime) (hmp : 2 * m < p)
    (hd : p ∣ w m - 1) (hw : w (m * p) ≡ 1 [MOD m]) : m = 29 ∧ p = 937 := by
  obtain ⟨fs, hprod, hfsP, hbig⟩ := row_of_le h2 h140
  obtain ⟨x, hx, rfl⟩ := mem_of_prime_dvd_fprod hp hfsP (by rw [hprod]; exact hd)
  have hc := (hbig x hx hmp).2
  simp only [candOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.any_eq_true,
    bne_iff_ne, ne_eq] at hc
  rcases hc with ((heven | ⟨rfl, hq⟩) | ⟨rfl, hq⟩) | ⟨r, hr, hluc⟩
  · -- `m` even: `w (m p)` is even, but `w (m p) ≡ 1 (mod 2)`
    exfalso
    have hp2 : x.1 ≠ 2 := by omega
    obtain ⟨j, o, ho, hmo⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
    have hodd : Odd (o * x.1) := ho.mul (hp.odd_of_ne_two hp2)
    have h3 : 3 ≤ o * x.1 := by
      have := ho.pos
      have : 3 ≤ x.1 := by omega
      nlinarith
    have hev : 2 ∣ w (m * x.1) := by
      rw [hmo, mul_assoc]
      exact two_dvd_w_two_pow_mul hodd h3 j
    have h1 : w (m * x.1) % 2 = 1 := hw.of_dvd (Nat.dvd_of_mod_eq_zero heven)
    omega
  · exact ⟨rfl, hq⟩
  · -- `(m, p) = (9, 37)`: `w (9 · 37) ≡ w 37 ≡ 7 (mod 9)`
    exfalso
    rw [hq] at hw
    have h9 : w (37 * 3 ^ 2) ≡ w 37 [MOD 9] := w_mul_three_pow_modEq_nine 37 2
    rw [show 37 * 3 ^ 2 = 9 * 37 by norm_num] at h9
    have := h9.symm.trans hw
    unfold Nat.ModEq at this
    rw [w_37_mod_9] at this
    norm_num at this
  · -- Lucas's theorem modulo a prime `r ∣ m`
    exfalso
    simp only [primeDivs, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨-, hrm, hrp⟩ := hr
    have hrp := tdPrime_sound hrp
    rw [lucasMod_eq hrp] at hluc
    have h1 := hw.of_dvd (Nat.dvd_of_mod_eq_zero hrm)
    unfold Nat.ModEq w at h1
    rw [Nat.mod_eq_of_lt hrp.one_lt] at h1
    exact hluc h1

/-! ### Lemma A does not chain to modulus `p ^ (3 k)` -/

/-- `w 50 ≢ w 2 (mod 5 ^ 6)`: with `m = 2`, `p = 5`, `k = 2`, the congruence
`w (m p ^ k) ≡ w m` holds modulo `p ^ 3` (Lemma C) but not modulo `p ^ (3 k)`. -/
theorem not_w_mul_pow_modEq_cube_mul : ¬ w (2 * 5 ^ 2) ≡ w 2 [MOD 5 ^ (3 * 2)] := by
  rw [w_eq_div (by norm_num), w_eq_div (by norm_num)]
  unfold Nat.ModEq
  decide +kernel

end WolstenholmeConversePrimePowers
