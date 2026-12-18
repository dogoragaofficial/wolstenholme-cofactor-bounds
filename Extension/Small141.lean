/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extension.Small

/-!
# An independent certificate for cofactor 141

The six distinct primes dividing `w 141 - 1` all give `w (141 * p) ≡ 0`
modulo three. We supply the complete factorizations of `N - 1` for eleven
primality certificates and use trial division for their small leaves.
This proof does not invoke the interval table or a prime search hypothesis.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers.Extension

namespace Audit141

def factors : List (ℕ × ℕ) :=
  [(641, 1), (130927, 1), (915900409, 1), (10891209493, 1), (12581038747, 1),
   (17511815216449084992069483586440260783550302743, 1)]

def certs : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(12720839, 17, [(2, 1), (13, 1), (489263, 1)]),
   (915900409, 11, [(2, 3), (3, 2), (12720839, 1)]),
   (10891209493, 7, [(2, 2), (3, 2), (29, 1), (2243, 1), (4651, 1)]),
   (12581038747, 2, [(2, 1), (3, 5), (19, 1), (883, 1), (1543, 1)]),
   (1249416451, 2, [(2, 1), (3, 2), (5, 2), (59, 1), (47059, 1)]),
   (4083092961869, 3, [(2, 2), (19, 1), (43, 1), (1249416451, 1)]),
   (537718844520376087, 3, [(2, 1), (3, 1), (47, 1), (467, 1), (4083092961869, 1)]),
   (2381811121, 37, [(2, 4), (3, 2), (5, 1), (13, 1), (19, 1), (59, 1), (227, 1)]),
   (16291588067641, 7, [(2, 3), (3, 2), (5, 1), (19, 1), (2381811121, 1)]),
   (16058781274154410111, 3,
     [(2, 1), (3, 1), (5, 1), (11, 1), (29, 1), (103, 1), (16291588067641, 1)]),
   (17511815216449084992069483586440260783550302743, 3,
     [(2, 1), (3, 2), (661, 1), (170447, 1), (537718844520376087, 1),
      (16058781274154410111, 1)])]

theorem certs_ok : certs.all (certOK (certs.map Prod.fst)) = true := by decide +kernel

theorem product_eq : fprod factors = w 141 - 1 := by
  rw [w_eq_wFast (by decide : 1 ≤ 141)]
  decide +kernel

theorem factors_ok (x : ℕ × ℕ) (hx : x ∈ factors) :
    x.1.Prime ∧ ¬ x.1 ^ 2 ∣ w 141 - 1 ∧ w (141 * x.1) % 3 = 0 := by
  have ht : factors.all (fun a =>
      ((certs.map Prod.fst).contains a.1 || tdPrime a.1) &&
      (wFast 141 - 1) % (a.1 ^ 2) != 0 &&
      lucasMod 3 (2 * (141 * a.1) - 1) (141 * a.1 - 1) == 0) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp ht x hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne,
    beq_iff_eq, lucasMod_eq Nat.prime_three] at hc
  obtain ⟨⟨hprime, hsq⟩, hres⟩ := hc
  refine ⟨?_, ?_, hres⟩
  · rcases hprime with hm | htd
    · obtain ⟨c, hc, heq⟩ := List.mem_map.mp hm
      rw [← heq]
      exact certs_sound certs_ok c hc
    · exact tdPrime_sound htd
  · rw [w_eq_wFast (by decide : 1 ≤ 141)]
    exact fun h => hsq (Nat.mod_eq_zero_of_dvd h)

end Audit141

/-- This conclusion even permits the primes three and 47 dividing the multiplier. -/
theorem cofactor141_all {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ¬ PassesC (141 * p ^ k) 1 := by
  by_cases h2 : p = 2
  · subst p
    rw [mul_comm]
    exact not_passesC_one_two_pow_mul ⟨70, by decide⟩ (by decide) hk
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  intro hc
  have hdiv := smallDivisor hp hp3 hc
  have he : 2 ≤ smallPrecision p := by
    unfold smallPrecision
    split <;> decide
  have hd : p ∣ w 141 - 1 :=
    (dvd_pow_self p (by omega : min k (smallPrecision p) ≠ 0)).trans hdiv
  rw [← Audit141.product_eq] at hd
  obtain ⟨x, hx, rfl⟩ := mem_of_prime_dvd_fprod hp
    (fun x hx => (Audit141.factors_ok x hx).1) hd
  obtain ⟨-, hsq, hres⟩ := Audit141.factors_ok x hx
  have hk1 : k = 1 := by
    by_contra hk1
    exact hsq ((pow_dvd_pow x.1 (by omega : 2 ≤ min k (smallPrecision x.1))).trans hdiv)
  rw [hk1, pow_one] at hc
  unfold PassesC at hc
  rw [pow_one] at hc
  have h : w (141 * x.1) % 3 = 1 :=
    hc.of_dvd (dvd_mul_of_dvd_left (by decide : 3 ∣ 141) x.1)
  exact (by decide : (0 : ℕ) ≠ 1) (hres.symm.trans h)

end WolstenholmeConversePrimePowers.Extension
