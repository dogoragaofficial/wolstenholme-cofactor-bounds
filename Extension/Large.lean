module

public import Extension.Small

/-! A factor table for odd cofactors only. The row test uses a digit witness at
a prime of m. The theorem below depends only on the checked data, with no bound
on the size of p or the exponent k. -/

@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension

abbrev Cert := ℕ × ℕ × List (ℕ × ℕ)
abbrev Row := ℕ × List (ℕ × ℕ)

def verifyRow (pool : List ℕ) (row : Row) : Bool :=
  let m := row.1
  let D := wFast m - 1
  fprod row.2 == D && row.2.all fun x =>
    (pool.contains x.1 || tdPrime x.1) &&
      (decide (x.1 ≤ 2*m) || (D % (x.1^2) != 0 && smallWitness m x.1))

theorem row_eliminates {cs : List Cert} {m p k : ℕ} {fs : List (ℕ × ℕ)}
    (hc : cs.all (certOK (cs.map Prod.fst)) = true)
    (hr : verifyRow (cs.map Prod.fst) (m, fs) = true)
    (hm : 141 ≤ m) (hp : p.Prime) (hlt : m < p) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 := by
  intro h
  have hp5 : 5 ≤ p := by omega
  have hd := pow_min_dvd_of_passesC hp hp5 h
  have hd1 : p ∣ w m - 1 :=
    (dvd_pow_self _ (by omega : min (1*k) 3 ≠ 0)).trans hd
  have h2 := two_mul_lt_of_dvd_w_sub_one hp (by omega) hlt hd1
  simp only [verifyRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, bne_iff_ne] at hr
  have hpall : ∀ x ∈ fs, x.1.Prime := by
    intro x hx
    rcases (hr.2 x hx).1 with hin | ht
    · obtain ⟨c, hmem, he⟩ := List.mem_map.mp hin
      rw [← he]
      exact certs_sound hc c hmem
    · exact tdPrime_sound ht
  rw [w_eq_wFast (by omega : 1 ≤ m)] at hd hd1
  obtain ⟨x, hx, he⟩ := mem_of_prime_dvd_fprod hp hpall (by rw [hr.1]; exact hd1)
  have hcand := (hr.2 x hx).2
  rw [he] at hcand
  rcases hcand with hle | ⟨hsq,hw⟩
  · omega
  rcases Nat.eq_or_lt_of_le hk with heq | hgt
  · rw [← heq, pow_one] at h
    exact smallWitness_sound hw h
  · exact hsq (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (by omega : 2 ≤ min (1*k) 3)).trans hd))

/-- No branch depends on testing the original integer up to a size limit. -/
theorem eliminate {cs : List Cert} {rows : List Row} {m p k : ℕ}
    (hc : cs.all (certOK (cs.map Prod.fst)) = true)
    (hrows : rows.all (verifyRow (cs.map Prod.fst)) = true)
    (hm : 141 ≤ m) (hmax : m ≤ 250)
    (hkey : m % 2 = 1 → m ∈ rows.map Prod.fst)
    (hp : p.Prime) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 := by
  rcases lt_trichotomy p m with hlt | heq | hgt
  · exact smallPrime hm hmax hp hlt hpd hk
  · exact absurd (dvd_of_eq heq) hpd
  rcases Nat.even_or_odd m with he | ho
  · exact not_passesC_one_of_even_mul (by omega) he hp (by omega) hk
  obtain ⟨⟨j,fs⟩, hj, hjm⟩ := List.mem_map.mp (hkey (Nat.odd_iff.mp ho))
  change j = m at hjm
  subst j
  exact row_eliminates hc (List.all_eq_true.mp hrows _ hj) hm hp hgt hk

end WolstenholmeConversePrimePowers.Extension
