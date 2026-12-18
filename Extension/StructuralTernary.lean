module

public import WolstenholmeConversePrimePowers.PrimePowers
public import Mathlib.Data.Nat.Digits.Defs

/-!
A lift of the carry-free ternary digit test from 3 to 9.
For a ternary word on {0,1}, every one contributes a factor of 2 to the
central binomial coefficient, and every adjacent pair contributes a further 4.
Pairs overlap. The word 111 has two pairs.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

open Nat

/-- Count overlapping occurrences of 11, in least-significant-digit-first order. -/
def ternaryPairs : List ℕ → ℕ
  | [] => 0
  | d :: ds => ternaryPairs ds + if d = 1 ∧ ds.headD 0 = 1 then 1 else 0

private theorem central_three (a : ℕ) :
    centralBinom (3 * a) ≡ centralBinom a [MOD 9] := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [mul_zero]
  · rw [← two_mul_w (by omega : 1 ≤ 3 * a), ← two_mul_w ha, mul_comm 3 a]
    exact (w_mul_three_pow_modEq_nine a 1).mul_left 2

/-- The factor 3a+1 cancels modulo 9. Squaring it gives 6a+1 modulo 9. -/
theorem central_three_add_one (a : ℕ) :
    centralBinom (3 * a + 1) ≡ 2 * (3 * a + 1) * centralBinom a [MOD 9] := by
  have hc : Nat.Coprime 9 (3 * a + 1) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ 3 * a + 1)).pow_left 2
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc (3 * a + 1)]
  have he : 2 * (2 * (3 * a) + 1) ≡ (3 * a + 1) * (2 * (3 * a + 1)) [MOD 9] := by
    rw [Nat.modEq_iff_dvd]
    exact ⟨2 * (a : ℤ) ^ 2, by push_cast; ring⟩
  exact he.mul (central_three a)

private theorem ternary_head {ds : List ℕ} (hd : ∀ d ∈ ds, d ≤ 1) :
    ofDigits 3 ds % 3 = ds.headD 0 ∧ ds.headD 0 ≤ 1 := by
  cases ds with
  | nil => exact ⟨rfl, by decide⟩
  | cons d ds =>
    have h := hd d List.mem_cons_self
    rw [Nat.ofDigits_cons]
    change (d + 3 * ofDigits 3 ds) % 3 = d ∧ d ≤ 1
    omega

/-- Modulo 9 formula for any word, allowing zeros at the high end. -/
theorem central_ternary_word {ds : List ℕ} (hd : ∀ d ∈ ds, d ≤ 1) :
    centralBinom (ofDigits 3 ds) ≡ 2 ^ (ds.count 1 + 2 * ternaryPairs ds) [MOD 9] := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have h := hd d List.mem_cons_self
    have ht : ∀ e ∈ ds, e ≤ 1 := fun e he => hd e (List.mem_cons_of_mem _ he)
    specialize ih ht
    rw [Nat.ofDigits_cons, ternaryPairs]
    interval_cases d
    · simp only [zero_add, List.count_cons_of_ne (by decide : (0 : ℕ) ≠ 1),
        Nat.zero_ne_one, false_and, ite_false, add_zero]
      exact (central_three _).trans ih
    · rw [add_comm 1, List.count_cons_self]
      obtain ⟨hm, hl⟩ := ternary_head ht
      by_cases hh : ds.headD 0 = 1
      · rw [ite_eq_left ⟨rfl, hh⟩,
          show ds.count 1 + 1 + 2 * (ternaryPairs ds + 1) =
            3 + (ds.count 1 + 2 * ternaryPairs ds) by omega, pow_add]
        have h8 : 2 * (3 * ofDigits 3 ds + 1) ≡ 2 ^ 3 [MOD 9] := by
          unfold Nat.ModEq
          omega
        exact (central_three_add_one _).trans (h8.mul ih)
      · rw [ite_eq_right (fun h => hh h.2),
          show ds.count 1 + 1 + 2 * (ternaryPairs ds + 0) =
            1 + (ds.count 1 + 2 * ternaryPairs ds) by omega, pow_add]
        have h2 : 2 * (3 * ofDigits 3 ds + 1) ≡ 2 ^ 1 [MOD 9] := by
          unfold Nat.ModEq
          omega
        exact (central_three_add_one _).trans (h2.mul ih)

theorem central_ternary {m : ℕ} (hd : ∀ d ∈ Nat.digits 3 m, d ≤ 1) :
    centralBinom m ≡ 2 ^ ((Nat.digits 3 m).count 1 + 2 * ternaryPairs (Nat.digits 3 m)) [MOD 9] := by
  simpa only [Nat.ofDigits_digits] using central_ternary_word hd

private theorem two_pow_mod_nine (a : ℕ) : 2 ^ a ≡ 2 [MOD 9] ↔ a % 6 = 1 := by
  have h : 2 ^ a ≡ 2 ^ (a % 6) [MOD 9] := by
    have e : 2 ^ 6 ≡ 1 [MOD 9] := by decide
    calc
      2 ^ a = 2 ^ (a % 6) * (2 ^ 6) ^ (a / 6) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2 ^ (a % 6) * 1 ^ (a / 6) [MOD 9] := (e.pow _).mul_left _
      _ = _ := by rw [one_pow, mul_one]
  have hsmall : ∀ b : ℕ, b < 6 → (2 ^ b ≡ 2 [MOD 9] ↔ b = 1) := by
    intro b hb
    interval_cases b <;> decide
  rw [← hsmall (a % 6) (Nat.mod_lt _ (by decide))]
  exact ⟨fun ha => h.symm.trans ha, h.trans⟩

/-- Exact mod-9 test under the carry-free hypothesis. -/
theorem w_ternary_mod_nine_iff {m : ℕ} (hm : 1 ≤ m)
    (hd : ∀ d ∈ Nat.digits 3 m, d ≤ 1) :
    w m ≡ 1 [MOD 9] ↔
      ((Nat.digits 3 m).count 1 + 2 * ternaryPairs (Nat.digits 3 m)) % 6 = 1 := by
  rw [← two_pow_mod_nine]
  have hc := central_ternary hd
  rw [← two_mul_w hm] at hc
  constructor
  · intro h
    exact hc.symm.trans (by simpa only [mul_one] using h.mul_left 2)
  · intro h
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 9 2)
    rw [mul_one]
    exact hc.trans h

/-- A necessary digit condition for C_r on m times 3^k when k*r ≥ 2. -/
theorem ternary_pairs_of_passesC {m k r : ℕ} (hm : 1 ≤ m) (hkr : 2 ≤ k * r)
    (hd : ∀ d ∈ Nat.digits 3 m, d ≤ 1) (h : PassesC (m * 3 ^ k) r) :
    ((Nat.digits 3 m).count 1 + 2 * ternaryPairs (Nat.digits 3 m)) % 6 = 1 := by
  have h9 : 9 ∣ (m * 3 ^ k) ^ r := by
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow 3 hkr).mul_left _
  exact (w_ternary_mod_nine_iff hm hd).mp
    ((w_mul_three_pow_modEq_nine m k).symm.trans (Nat.ModEq.of_dvd h9 h))

/-- A word with s ones has at most s - 1 overlapping pairs of ones. -/
theorem ternaryPairs_le (ds : List ℕ) : ternaryPairs ds ≤ ds.count 1 - 1 := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    rw [ternaryPairs]
    by_cases h : d = 1
    · subst d
      rw [List.count_cons_self]
      by_cases hh : ds.headD 0 = 1
      · have hp : 0 < ds.count 1 := by
          cases ds with
          | nil => contradiction
          | cons b bs =>
            change b = 1 at hh
            rw [hh, List.count_cons_self]
            omega
        rw [ite_eq_left ⟨rfl, hh⟩]
        omega
      · rw [ite_eq_right (fun h => hh h.2)]
        omega
    · rw [List.count_cons_of_ne h, ite_eq_right (fun h' => h h'.1), add_zero]
      exact ih

private theorem ternary_empty {ds : List ℕ} (hd : ∀ d ∈ ds, d ≤ 1) (hz : ds.count 1 = 0) :
    ofDigits 3 ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hh := hd d List.mem_cons_self
    have hn : d ≠ 1 := by
      intro he
      rw [he, List.count_cons_self] at hz
      omega
    rw [List.count_cons_of_ne hn] at hz
    rw [Nat.ofDigits_cons, ih (fun e he => hd e (List.mem_cons_of_mem _ he)) hz]
    omega

/-- If all ones are adjacent and the first digit is 1, the value is a repunit. -/
theorem ternary_run {ds : List ℕ} (hd : ∀ d ∈ ds, d ≤ 1)
    (hh : ds.headD 0 = 1) (he : ternaryPairs ds + 1 = ds.count 1) :
    2 * ofDigits 3 ds + 1 = 3 ^ ds.count 1 := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    change d = 1 at hh
    subst d
    have ht : ∀ e ∈ ds, e ≤ 1 := fun e he => hd e (List.mem_cons_of_mem _ he)
    rw [ternaryPairs, List.count_cons_self] at he
    rw [Nat.ofDigits_cons, List.count_cons_self, pow_succ]
    by_cases h : ds.headD 0 = 1
    · rw [ite_eq_left ⟨rfl, h⟩] at he
      have := ih ht h (by omega)
      omega
    · rw [ite_eq_right (fun h' => h h'.2)] at he
      have hle := ternaryPairs_le ds
      have hz : ds.count 1 = 0 := by omega
      rw [ternary_empty ht hz, hz]
      decide

private theorem ternary_three_run {ds : List ℕ} (hd : ∀ d ∈ ds, d ≤ 1)
    (hs : ds.count 1 = 3) (ht : ternaryPairs ds = 2) :
    ∃ j : ℕ, ofDigits 3 ds = 13 * 3 ^ j := by
  induction ds with
  | nil => simp at hs
  | cons d ds ih =>
    have hh := hd d List.mem_cons_self
    interval_cases d
    · rw [List.count_cons_of_ne (by decide : (0 : ℕ) ≠ 1)] at hs
      rw [ternaryPairs, ite_eq_right (fun he => Nat.zero_ne_one he.1), add_zero] at ht
      obtain ⟨j, hj⟩ := ih (fun e he => hd e (List.mem_cons_of_mem _ he)) hs ht
      exact ⟨j + 1, by rw [Nat.ofDigits_cons, hj, pow_succ]; ring⟩
    · have hrun := ternary_run hd rfl (by omega)
      rw [hs] at hrun
      exact ⟨0, by norm_num at hrun ⊢; omega⟩

/-- Under the mod-9 test the only possible three-one pattern is a shifted 111. -/
theorem three_ones_exception {m : ℕ} (hd : ∀ d ∈ Nat.digits 3 m, d ≤ 1)
    (hs : (Nat.digits 3 m).count 1 = 3) (hw : w m ≡ 1 [MOD 9]) :
    ∃ j : ℕ, m = 13 * 3 ^ j := by
  have hm : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega, Nat.digits_zero] at hs
    contradiction
  have h := (w_ternary_mod_nine_iff hm hd).mp hw
  have hle := ternaryPairs_le (Nat.digits 3 m)
  simpa only [Nat.ofDigits_digits] using ternary_three_run hd hs (by omega)

private theorem w_factorial_cert {n t : ℕ} (hn : 1 ≤ n)
    (h : t * (n - 1).factorial * n.factorial = (2 * n - 1).factorial) : w n = t := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 1))
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
  exact (w_mul_factorial hn).trans h.symm

/-- The exception 111 is excluded modulo 81 for k*r ≥ 4, and modulo 13 otherwise.
The four small binomial values use factorial identities, with no imported search table. -/
theorem not_passesC_thirteen_three {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ¬ PassesC (13 * 3 ^ k) r := by
  intro h
  unfold PassesC at h
  by_cases h4 : 4 ≤ k * r
  · have h81 : 81 ∣ (13 * 3 ^ k) ^ r := by
      rw [mul_pow, ← pow_mul]
      exact (pow_dvd_pow 3 h4).mul_left _
    have h39 : w 39 ≡ 1 [MOD 81] :=
      ((w_mul_three_pow_modEq 13 hk).of_dvd (by decide : 81 ∣ 243)).symm.trans (h.of_dvd h81)
    rw [show w 39 = 13608507434599516007800 from
      w_factorial_cert (by decide) (by decide +kernel)] at h39
    exact absurd h39 (by decide)
  · have h13 : 13 ∣ (13 * 3 ^ k) ^ r :=
      (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
    have hl := (w_mul_pow_modEq_cube (by decide : Nat.Prime 13) (by decide) (3 ^ k) 1).of_dvd
      (by decide : 13 ∣ 13 ^ 3)
    rw [pow_one, mul_comm (3 ^ k) 13] at hl
    have hw := hl.symm.trans (h.of_dvd h13)
    have hk3 : k ≤ 3 := by nlinarith
    interval_cases k
    · rw [pow_one, w_three] at hw
      exact absurd hw (by decide)
    · rw [show w (3 ^ 2) = 24310 from w_factorial_cert (by decide) (by decide +kernel)] at hw
      exact absurd hw (by decide)
    · rw [show w (3 ^ 3) = 973469712824056 from
          w_factorial_cert (by decide) (by decide +kernel)] at hw
      exact absurd hw (by decide)

/-- Every cofactor with exactly three ternary ones and no twos fails for k*r ≥ 2.
No bound on its size, no restrictions on the gaps and no primality hypothesis. -/
theorem not_passesC_three_ternary_ones {m k r : ℕ} (hkr : 2 ≤ k * r)
    (hd : ∀ d ∈ Nat.digits 3 m, d ≤ 1) (hs : (Nat.digits 3 m).count 1 = 3) :
    ¬ PassesC (m * 3 ^ k) r := by
  intro h
  have h9 : 9 ∣ (m * 3 ^ k) ^ r := by
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow 3 hkr).mul_left _
  obtain ⟨j, hj⟩ := three_ones_exception hd hs
    ((w_mul_three_pow_modEq_nine m k).symm.trans (Nat.ModEq.of_dvd h9 h))
  rw [hj, mul_assoc, ← pow_add] at h
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_right (by omega : 0 < k * r)
  have hr : 1 ≤ r := Nat.pos_of_mul_pos_left (by omega : 0 < k * r)
  exact not_passesC_thirteen_three (by omega : 1 ≤ j + k) hr h

/-- A digit 2 anywhere forces a factor of 3, by the same recurrence. -/
private theorem ternary_no_two_word {ds : List ℕ} (hd : ∀ d ∈ ds, d < 3)
    (hu : ¬ 3 ∣ centralBinom (ofDigits 3 ds)) : ∀ d ∈ ds, d ≤ 1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hh := hd d List.mem_cons_self
    specialize ih (fun e he => hd e (List.mem_cons_of_mem _ he))
    rw [Nat.ofDigits_cons] at hu
    have hh' : d ≤ 1 := by
      by_contra! h
      have he : d + 3 * ofDigits 3 ds = 3 * ofDigits 3 ds + 1 + 1 := by omega
      rw [he] at hu
      have hc : 3 ∣ (3 * ofDigits 3 ds + 1 + 1) * centralBinom (3 * ofDigits 3 ds + 1 + 1) := by
        rw [Nat.succ_mul_centralBinom_succ]
        exact ((show 3 ∣ 2 * (3 * ofDigits 3 ds + 1) + 1 by omega).mul_left 2).mul_right _
      exact hu ((Nat.prime_three.dvd_mul.mp hc).resolve_left (by omega))
    have ht : ¬ 3 ∣ centralBinom (ofDigits 3 ds) := by
      intro h3
      apply hu
      rw [Nat.modEq_zero_iff_dvd.symm]
      interval_cases d
      · rw [zero_add]
        exact ((central_three _).of_dvd (by decide : 3 ∣ 9)).trans h3.modEq_zero_nat
      · rw [add_comm 1]
        exact ((central_three_add_one _).of_dvd (by decide : 3 ∣ 9)).trans
          (h3.mul_left _).modEq_zero_nat
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hh'
    · exact ih ht e he

/-- Complete local test modulo 9 for positive m, including the carry condition. -/
theorem w_mod_nine_iff_digits {m : ℕ} (hm : 1 ≤ m) :
    w m ≡ 1 [MOD 9] ↔ (∀ d ∈ Nat.digits 3 m, d ≤ 1) ∧
      ((Nat.digits 3 m).count 1 + 2 * ternaryPairs (Nat.digits 3 m)) % 6 = 1 := by
  constructor
  · intro hw
    have hu : ¬ 3 ∣ centralBinom (ofDigits 3 (Nat.digits 3 m)) := by
      rw [Nat.ofDigits_digits, ← two_mul_w hm]
      intro h3
      have h := h3.modEq_zero_nat.symm.trans ((hw.of_dvd (by decide : 3 ∣ 9)).mul_left 2)
      exact absurd h (by decide)
    have hd := ternary_no_two_word (fun _ h => Nat.digits_lt_base (by decide) h) hu
    exact ⟨hd, (w_ternary_mod_nine_iff hm hd).mp hw⟩
  · rintro ⟨hd, he⟩
    exact (w_ternary_mod_nine_iff hm hd).mpr he

/-- Global exclusion for three ternary ones, with arbitrary additional digits.
For C₁ it suffices that 9 divides n. For C₂ or C₃ it suffices that 3 divides n. -/
theorem not_passesC_of_ternary_count_three {n r : ℕ} (h9 : 9 ∣ n ^ r)
    (hs : (Nat.digits 3 n).count 1 = 3) : ¬ PassesC n r := by
  intro h
  have hn : 1 ≤ n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.digits_zero] at hs
    contradiction
  have hw : w n ≡ 1 [MOD 9] := Nat.ModEq.of_dvd h9 h
  obtain ⟨j, hj⟩ := three_ones_exception ((w_mod_nine_iff_digits hn).mp hw).1 hs hw
  have hr : 1 ≤ r := by
    by_contra! hz
    rw [show r = 0 by omega, pow_zero] at h9
    omega
  have h3 := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 9).trans h9)
  have hk : 1 ≤ j := by
    by_contra! hz
    rw [hj, show j = 0 by omega, pow_zero, mul_one] at h3
    omega
  rw [hj] at h
  exact not_passesC_thirteen_three hk hr h

#print axioms w_mod_nine_iff_digits
#print axioms not_passesC_of_ternary_count_three

#print axioms three_ones_exception
#print axioms not_passesC_thirteen_three
#print axioms not_passesC_three_ternary_ones

#print axioms central_ternary
#print axioms w_ternary_mod_nine_iff
#print axioms ternary_pairs_of_passesC

end WolstenholmeConversePrimePowers.Extension
