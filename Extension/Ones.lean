module

public import WolstenholmeConversePrimePowers.PrimePowers

/-!
Binary digit patterns in an odd prime base.  The list starts at the units end.
An entry d means that the next 1 is d+1 positions away.  Thus zeros in the
list represent adjacent ones.  No bound on the entries or length is needed.
-/

@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Ones

def value (p : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds => value p ds * p ^ (d+1) + 1

def near : List ℕ → ℕ
  | 0 :: _ => 1
  | _ => 0

def adj : List ℕ → ℕ
  | [] => 0
  | d :: ds => adj ds + near (d :: ds)

def two : List ℕ → ℕ
  | [] => 0
  | 0 :: ds => two ds + near ds
  | 1 :: ds => two ds + 1
  | (_+2) :: ds => two ds

theorem bounds (ds : List ℕ) :
    adj ds ≤ ds.length ∧ two ds + near ds ≤ ds.length ∧
    (adj ds = 0 ∨ two ds < ds.length) := by
  induction ds with
  | nil => simp [adj, two, near]
  | cons d ds ih =>
    match d with
    | 0 => simp only [adj, two, near, List.length_cons] at ih ⊢; omega
    | 1 => simp only [adj, two, near, List.length_cons]; omega
    | d+2 => simp only [adj, two, near, List.length_cons]; omega

theorem value_pos (p : ℕ) (ds : List ℕ) : 1 ≤ value p ds := by
  cases ds <;> simp [value]

section Algebra
variable {R : Type*} [CommRing R]

def jet (P a b : R) : R := 1 + P*a + P^2*b

theorem jet_mul {P : R} (h : P^3 = 0) (a b c d : R) :
    jet P a b * jet P c d = jet P (a+c) (b+d+a*c) := by
  unfold jet
  linear_combination (a*d+b*c+P*b*d) * h

theorem bump {x y z : R} (h : (x+1)*y = 2*(2*x+1)*z) (hx : x^3 = 0) :
    y = 2*z*(1+x-x^2) := by
  linear_combination (1-x+x^2)*h + (4*z-y)*hx

theorem jet_one {P : R} (h : P^3 = 0) (e : R) :
    1 + (P + P^2*e) - (P + P^2*e)^2 = jet P 1 (e-1) := by
  unfold jet
  linear_combination -(2*e+P*e^2) * h

theorem jet_two {P : R} (h : P^3 = 0) :
    1 + P^2 - (P^2)^2 = jet P 0 1 := by
  unfold jet
  linear_combination -P*h
end Algebra

variable {p : ℕ}

theorem nilpotent (p : ℕ) : (p : ZMod (p^3))^3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem shift (p : ℕ) (ds : List ℕ) :
    (value p ds : ZMod (p^3))*p = p + (p : ZMod (p^3))^2 * near ds := by
  have h := nilpotent p
  have h1 (a : ℕ) :
      ((a : ZMod (p^3))*p + 1) * p^2 = (p : ZMod (p^3))^2 := by
    linear_combination (a : ZMod (p^3)) * h
  cases ds with
  | nil => simp [value, near]
  | cons d ds =>
    have hv : (value p ds : ZMod (p^3)) * p^2 = (p : ZMod (p^3))^2 := by
      cases ds with
      | nil => simp [value]
      | cons j js =>
        rw [value, pow_succ p j, ← mul_assoc, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
        exact h1 _
    cases d with
    | zero =>
      simp only [value, near, Nat.zero_add, pow_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      linear_combination hv
    | succ d =>
      simp only [value, near, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_zero, mul_zero, add_zero]
      rw [show d.succ + 1 = d + 2 from rfl, pow_add]
      linear_combination ((value p ds : ZMod (p^3)) * (p : ZMod (p^3))^d) * h

theorem shift2 (p : ℕ) (ds : List ℕ) :
    (value p ds : ZMod (p^3))*p^2 = (p : ZMod (p^3))^2 := by
  linear_combination (p : ZMod (p^3)) * shift p ds +
    (near ds : ZMod (p^3)) * nilpotent p

theorem step (hp : p.Prime) (hp5 : 5 ≤ p) (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (w (m * p ^ k + 1) : ZMod (p^3)) =
      2 * w m * (1 + (m : ZMod (p^3))*p^k - ((m : ZMod (p^3))*p^k)^2) := by
  have hd : p^3 ∣ (m * p^k)^3 := pow_dvd_pow_of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : k ≠ 0)) _) _
  have hx : ((m : ZMod (p^3))*p^k)^3 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hd
  have hr := congrArg (fun x : ℕ => (x : ZMod (p^3)))
    (succ_mul_w_succ (m := m * p^k) (Nat.mul_pos hm (pow_pos hp.pos _)))
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (w_mul_pow_modEq_cube hp hp5 m k)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, he] at hr
  exact bump hr hx

/-- Two local pair counts determine the full residue modulo the cube. -/
theorem formula (hp : p.Prime) (hp5 : 5 ≤ p) (ds : List ℕ) :
    (w (value p ds) : ZMod (p^3)) =
      2^ds.length * jet (p : ZMod (p^3)) (adj ds)
        ((two ds : ZMod (p^3)) - adj ds + (adj ds).choose 2) := by
  have h := nilpotent p
  induction ds with
  | nil => simp [value, w_one, jet, two, adj]
  | cons d ds ih =>
    rw [value, step hp hp5 _ _ (value_pos p ds) (by omega), ih, List.length_cons, pow_succ _ ds.length]
    match d with
    | 0 =>
      rw [Nat.zero_add, pow_one, shift p ds, jet_one h]
      simp only [adj, near, two, show (adj ds + 1).choose 2 = adj ds + (adj ds).choose 2 from by
          simpa using Nat.choose_succ_succ' (adj ds) 1, Nat.cast_add, Nat.cast_one]
      rw [mul_assoc (2 : ZMod (p^3)), mul_assoc ((2 : ZMod (p^3))^ds.length), jet_mul h]
      ring_nf
    | 1 =>
      rw [show (1:ℕ)+1=2 from rfl, shift2 p ds, jet_two h]
      simp only [adj, near, two, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_assoc (2 : ZMod (p^3)), mul_assoc ((2 : ZMod (p^3))^ds.length), jet_mul h]
      ring_nf
    | d+2 =>
      rw [show d + 2 + 1 = d + 3 from rfl, pow_add, h]
      simp [two, adj, near]
      ring

end WolstenholmeConversePrimePowers.Extension.Ones
