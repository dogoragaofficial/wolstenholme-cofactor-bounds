module

public import Extension.Ones
public import WolstenholmeConversePrimePowers.Families

/-! A finite obstruction on two counts, independent of the width of the numeral. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Ones

variable {p k r : ℕ}

def L (p t a b : ℕ) := 2^t * (1+p*a+p^2*(b+a.choose 2))
def R (p t a : ℕ) := 1 + 2^t*p^2*a

theorem congruence (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ)
    (h : PassesC (value p ds * p^k) r) :
    L p ds.length (adj ds) (two ds) ≡ R p ds.length (adj ds) [MOD p^min (r*k) 3] := by
  have hw : w (value p ds) ≡ 1 [MOD p^min (r*k) 3] :=
    (modEq_one_iff_dvd_sub_one (w_pos _)).mpr (pow_min_dvd_of_passesC hp hp5 h)
  have hc : L p ds.length (adj ds) (two ds) ≡
      w (value p ds) + 2^ds.length*p^2*adj ds [MOD p^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold L
    push_cast
    rw [formula hp hp5 ds]
    unfold jet
    ring
  exact (hc.of_dvd (pow_dvd_pow _ (min_le_right _ _))).trans (hw.add_right _)

theorem prime_condition (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ)
    (hk : 1 ≤ r*k) (h : PassesC (value p ds * p^k) r) : p ∣ 2^ds.length - 1 := by
  have hc := (congruence hp hp5 ds h).of_dvd
    (dvd_pow_self p (by omega : min (r*k) 3 ≠ 0))
  apply (modEq_one_iff_dvd_sub_one (Nat.one_le_pow _ _ (by decide))).mp
  simpa [L, R, Nat.ModEq, Nat.add_mod, Nat.mul_mod, sq, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt] using hc

/-- All feasible pairs (A,B) are contained in this small triangle with one edge removed. -/
def closed (p t : ℕ) : Bool :=
  (List.range (t+1)).all fun a => (List.range (t+1)).all fun b =>
    (a != 0 && b == t) || L p t a b % p^3 != R p t a % p^3

theorem exclude (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ)
    (hk : 3 ≤ r*k) (hc : closed p ds.length = true) :
    ¬ PassesC (value p ds * p^k) r := by
  intro h
  obtain ⟨ha,hb,hb'⟩ := bounds ds
  have hrow := List.all_eq_true.mp hc (adj ds) (List.mem_range.mpr (by omega))
  have hcell := List.all_eq_true.mp hrow (two ds) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcell
  have hj := congruence hp hp5 ds h
  rw [min_eq_right hk] at hj
  exact hcell.elim (fun h => by omega) (fun h => h hj)

theorem exclude_three (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ) (ht : ds.length = 2)
    (hk : 1 ≤ r*k) : ¬ PassesC (value p ds * p^k) r := by
  intro h
  have hd := prime_condition hp hp5 ds hk h
  rw [ht] at hd
  have := Nat.le_of_dvd (by decide : 0 < 2^2 - 1) hd
  omega

/-- Five 1s, with arbitrary positive spacings, cannot pass at cubic precision. -/
theorem exclude_five (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ) (ht : ds.length = 4)
    (hk : 3 ≤ r*k) : ¬ PassesC (value p ds * p^k) r := by
  intro h
  have hd := prime_condition hp hp5 ds (by omega : 1 ≤ r*k) h
  rw [ht, show (2:ℕ)^4-1 = 3*5 from rfl] at hd
  rcases hp.dvd_mul.mp hd with h3 | h5
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    exact exclude hp hp5 ds hk (by rw [ht, he]; decide +kernel) h

/-- Fifteen 1s, again with arbitrary positive spacings. -/
theorem exclude_fifteen (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ) (ht : ds.length = 14)
    (hk : 3 ≤ r*k) : ¬ PassesC (value p ds * p^k) r := by
  intro h
  have hd := prime_condition hp hp5 ds (by omega : 1 ≤ r*k) h
  rw [ht, show (2:ℕ)^14-1 = 3*(43*127) from rfl] at hd
  rcases hp.dvd_mul.mp hd with h3 | h'
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  rcases hp.dvd_mul.mp h' with h43 | h127
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h43
    exact exclude hp hp5 ds hk (by rw [ht, he]; decide +kernel) h
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 127)).mp h127
    exact exclude hp hp5 ds hk (by rw [ht, he]; decide +kernel) h

end WolstenholmeConversePrimePowers.Extension.Ones
