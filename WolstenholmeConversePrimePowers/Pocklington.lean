/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Lucas

/-!
# Kernel-checkable primality and binomial residues

Boolean checkers, each with a soundness theorem, for evaluation by `decide +kernel` (whose
`Nat` arithmetic is GMP-backed). Every recursion is structural in a fuel argument; the branch
at fuel `0` is a specification that the evaluations in this library never reach.

* `tdPrime n`: trial division up to `√n` (`tdPrime_sound`).
* `powMod b e m = b ^ e % m` by binary exponentiation (`powMod_eq`).
* **Pocklington's criterion** (`pocklington`): if `F ∣ N - 1`, `N < (F + 1) ^ 2`,
  `a ^ (N - 1) ≡ 1 (mod N)` and `gcd(a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`,
  then `N` is prime. `pockOK` checks one certificate; `certOK` checks one certificate of a
  list against the list's numbers (`certs_sound`, by strong induction on `N`).
* `mem_of_prime_dvd_fprod`: a prime dividing `∏ q ^ e` over a list of primes `q` is one of them.
* `lucasMod r n k = C(n, k) % r` for a prime `r`, by Lucas's theorem (`lucasMod_eq`).
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-! ### Trial division -/

/-- `tdAux n fuel d = true` certifies that no `e` with `d ≤ e` and `e * e ≤ n` divides `n`. -/
def tdAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else tdAux n fuel (d + 1)

theorem tdAux_sound {n : ℕ} :
    ∀ fuel d, tdAux n fuel d = true → ∀ e, d ≤ e → e * e ≤ n → ¬ e ∣ n
  | 0, d, h => by simp [tdAux] at h
  | fuel + 1, d, h => by
    intro e hde hen hdiv
    simp only [tdAux] at h
    split_ifs at h with h1 h2
    · have := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact tdAux_sound fuel (d + 1) h e hlt hen hdiv

/-- Primality by trial division. -/
def tdPrime (n : ℕ) : Bool := 2 ≤ n && tdAux n n 2

theorem tdPrime_sound {n : ℕ} (h : tdPrime n = true) : n.Prime := by
  simp only [tdPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hmf := Nat.minFac_sq_le_self (by omega) hp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  exact tdAux_sound n 2 h (Nat.minFac n) hmp.two_le (by rw [← sq]; exact hmf) (Nat.minFac_dvd n)

/-! ### Modular exponentiation -/

/-- `powModAux m fuel b e acc = acc * b ^ e % m` (`powModAux_eq`). -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, e, acc => acc * b ^ e % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powModAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem powModAux_eq (m : ℕ) :
    ∀ fuel b e acc, powModAux m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e acc; rfl
  | succ fuel ih =>
    intro b e acc
    simp only [powModAux]
    split_ifs with he h2
    · subst he
      simp
    · rw [ih, ← ZMod.natCast_eq_natCast_iff']
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega]
      push_cast [ZMod.natCast_mod]
      ring
    · rw [ih, ← ZMod.natCast_eq_natCast_iff']
      conv_rhs => rw [show e = 2 * (e / 2) by omega]
      push_cast [ZMod.natCast_mod]
      ring

/-- `b ^ e % m` by binary exponentiation (fuel `512`: exponents below `2 ^ 512`). -/
def powMod (b e m : ℕ) : ℕ := powModAux m 512 b e 1

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  rw [powMod, powModAux_eq, one_mul]

/-! ### Pocklington's criterion -/

/-- **Pocklington's criterion.** If `F ∣ N - 1`, `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1 (mod N)`
and, for every prime `q ∣ F`, `a ^ ((N - 1) / q) - 1` is prime to `N` (stated with the residue
`a ^ ((N - 1) / q) % N + N - 1`), then `N` is prime: every prime `r ∣ N` has
`F ∣ ord_r(a) ∣ r - 1`, so `r > F ≥ √N`. -/
theorem pocklington {N F a : ℕ} (hN : 2 ≤ N) (hF : F ∣ N - 1) (hFN : N < (F + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hq : ∀ q, q.Prime → q ∣ F → Nat.gcd (a ^ ((N - 1) / q) % N + N - 1) N = 1) :
    N.Prime := by
  by_contra hNp
  have hr : (Nat.minFac N).Prime := Nat.minFac_prime (by omega)
  have hrN : Nat.minFac N ∣ N := Nat.minFac_dvd N
  have hr2 : Nat.minFac N ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  set r := Nat.minFac N with hr_def
  have := Fact.mk hr
  -- `a ^ k` modulo `r`, read off its residue modulo `N`
  have hcast : ∀ k, ((a ^ k % N : ℕ) : ZMod r) = (a : ZMod r) ^ k := by
    intro k
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq _ _).of_dvd hrN
  have hx1 : (a : ZMod r) ^ (N - 1) = 1 := by
    rw [← hcast, ha, Nat.cast_one]
  have hx0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hx1
    exact zero_ne_one hx1
  have hNr : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff N r).mpr hrN
  have hxq : ∀ q, q.Prime → q ∣ F → (a : ZMod r) ^ ((N - 1) / q) ≠ 1 := by
    intro q hqp hqF h1
    have h0 : ((a ^ ((N - 1) / q) % N + N - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hcast, h1, hNr]
      simp
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.dvd_gcd h0 hrN
    rw [hq q hqp hqF] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  obtain ⟨d, hd⟩ := orderOf_dvd_of_pow_eq_one hx1
  have hcop : Nat.Coprime F d := by
    apply Nat.coprime_of_dvd
    intro q hq hqF hqd
    obtain ⟨d', rfl⟩ := hqd
    apply hxq q hq hqF
    have : (N - 1) / q = orderOf (a : ZMod r) * d' := by
      rw [hd, show orderOf (a : ZMod r) * (q * d') = q * (orderOf (a : ZMod r) * d') by ring]
      exact Nat.mul_div_cancel_left _ hq.pos
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  have hFo : F ∣ orderOf (a : ZMod r) := hcop.dvd_of_dvd_mul_right (hd ▸ hF)
  have hor : orderOf (a : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hFr : F ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) (hFo.trans hor)
  have := hr.two_le
  have : (F + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-! ### Factor lists -/

/-- `∏ q ^ e` over a list of pairs `(q, e)`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => x.1 ^ x.2).prod

/-- A prime dividing `∏ q ^ e` over a list of primes `q` is one of the `q`. -/
theorem mem_of_prime_dvd_fprod {p : ℕ} (hp : p.Prime) :
    ∀ {fs : List (ℕ × ℕ)}, (∀ x ∈ fs, x.1.Prime) → p ∣ fprod fs → ∃ x ∈ fs, x.1 = p
  | [], _, h => by
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | x :: fs, hfs, h => by
    simp only [fprod, List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
    · refine ⟨x, List.mem_cons_self .., ?_⟩
      exact ((Nat.prime_dvd_prime_iff_eq hp (hfs x List.mem_cons_self)).mp
        (hp.dvd_of_dvd_pow h1)).symm
    · obtain ⟨y, hy, hyp⟩ :=
        mem_of_prime_dvd_fprod hp (fun y hy => hfs y (List.mem_cons_of_mem _ hy)) h2
      exact ⟨y, List.mem_cons_of_mem _ hy, hyp⟩

/-! ### Pocklington certificates -/

/-- One Pocklington certificate `(N, a, [(q, e)])` with `F = ∏ q ^ e`. -/
def pockOK (N a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  2 ≤ N && (N - 1) % fprod fs == 0 && N < (fprod fs + 1) ^ 2 && powMod a (N - 1) N == 1 &&
    fs.all fun x => Nat.gcd (powMod a ((N - 1) / x.1) N + N - 1) N == 1

theorem pockOK_sound {N a : ℕ} {fs : List (ℕ × ℕ)} (h : pockOK N a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : N.Prime := by
  simp only [pockOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    powMod_eq] at h
  obtain ⟨⟨⟨⟨hN, hF⟩, hFN⟩, ha⟩, hq⟩ := h
  refine pocklington hN (Nat.dvd_of_mod_eq_zero hF) hFN ha ?_
  intro q hq' hqF
  obtain ⟨x, hx, rfl⟩ := mem_of_prime_dvd_fprod hq' hfs hqF
  exact hq x hx

/-- One certificate of a list whose certified numbers are `all`: every factor `q` of `F` is
below `N` and is either in `all` or prime by trial division. -/
def certOK (all : List ℕ) (c : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  (c.2.2.all fun x => decide (x.1 < c.1) && (all.contains x.1 || tdPrime x.1)) &&
    pockOK c.1 c.2.1 c.2.2

/-- If every certificate of `L` passes `certOK` against the numbers of `L`, every number of
`L` is prime (strong induction on the number: each factor is smaller). -/
theorem certs_sound {L : List (ℕ × ℕ × List (ℕ × ℕ))}
    (h : L.all (certOK (L.map Prod.fst)) = true) : ∀ c ∈ L, c.1.Prime := by
  rw [List.all_eq_true] at h
  have key : ∀ n, ∀ c ∈ L, c.1 = n → c.1.Prime := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hcn
      have hc' := h c hc
      simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, List.contains_iff_mem] at hc'
      obtain ⟨hfs, hpock⟩ := hc'
      apply pockOK_sound hpock
      intro x hx
      obtain ⟨hlt, hmem⟩ := hfs x hx
      rcases hmem with hmem | htd
      · obtain ⟨c', hc'L, hc'x⟩ := List.mem_map.mp hmem
        rw [← hc'x]
        exact ih c'.1 (by rw [hc'x, ← hcn]; exact hlt) c' hc'L rfl
      · exact tdPrime_sound htd
  exact fun c hc => key c.1 c hc rfl

/-! ### Binomial residues by Lucas's theorem -/

/-- `C(a, b)` through factorials (fast in the kernel for small `a`). -/
def smallChoose (a b : ℕ) : ℕ := if b ≤ a then a.factorial / (b.factorial * (a - b).factorial)
  else 0

theorem smallChoose_eq (a b : ℕ) : smallChoose a b = Nat.choose a b := by
  unfold smallChoose
  split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- `C(n, k) % r` digit by digit in base `r` (`lucasAux_eq`, for a prime `r`). -/
def lucasAux (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, k => Nat.choose n k % r
  | fuel + 1, n, k =>
    if n = 0 then (if k = 0 then 1 % r else 0)
    else if smallChoose (n % r) (k % r) = 0 then 0
    else smallChoose (n % r) (k % r) * lucasAux r fuel (n / r) (k / r) % r

theorem lucasAux_eq {r : ℕ} (hr : r.Prime) :
    ∀ fuel n k, lucasAux r fuel n k = Nat.choose n k % r := by
  have := Fact.mk hr
  intro fuel
  induction fuel with
  | zero => intro n k; rfl
  | succ fuel ih =>
    intro n k
    simp only [lucasAux]
    have hL := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k)
      (p := r)).symm
    split_ifs with hn hk h0
    · subst hn hk
      simp
    · subst hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp
    · rw [smallChoose_eq] at h0
      rw [h0, zero_mul] at hL
      have h' : Nat.choose n k % r = 0 % r := hL.symm
      rw [h', Nat.zero_mod]
    · rw [ih, smallChoose_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      exact hL

/-- `C(n, k) % r` (fuel `512`: `n < 2 ^ 512`). -/
def lucasMod (r n k : ℕ) : ℕ := lucasAux r 512 n k

theorem lucasMod_eq {r : ℕ} (hr : r.Prime) (n k : ℕ) : lucasMod r n k = Nat.choose n k % r :=
  lucasAux_eq hr 512 n k

end WolstenholmeConversePrimePowers
