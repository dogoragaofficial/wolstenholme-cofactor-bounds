module

public import Extension.Ones

/-!
# Exact range of the two gap counts

An entry is the number of zeros between successive ones. A zero entry
counts toward `adj`. Each entry equal to one and each consecutive pair
of zero entries count toward `two`. A free gap has entry at least two.

The construction uses only 0, 1 and a freely chosen value `r + 2`.
-/

@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Ones

/-- All arithmetic here is in the natural numbers, including at length zero. -/
def PairFeasible (t a b : ℕ) : Prop :=
  a ≤ t ∧ (if a = 0 then b ≤ t else 2 * a ≤ b + t + 1 ∧ b < t)

private theorem pair_near_le (ds : List ℕ) : near ds ≤ 1 := by
  match ds with
  | [] => decide
  | 0 :: _ => exact le_rfl
  | (_+1) :: _ => exact Nat.zero_le _

/-- The extra unit on the right can only be needed at a leading zero. -/
theorem pair_lower (ds : List ℕ) :
    2 * adj ds ≤ two ds + ds.length + near ds := by
  induction ds with
  | nil => simp [adj, two, near]
  | cons d ds ih =>
    have hn := pair_near_le ds
    match d with
    | 0 =>
      change 2 * (adj ds + 1) ≤ two ds + near ds + (ds.length + 1) + 1
      omega
    | 1 => simp only [adj, two, near, List.length_cons]; omega
    | d+2 => simp only [adj, two, near, List.length_cons]; omega

theorem pair_bounds (ds : List ℕ) : PairFeasible ds.length (adj ds) (two ds) := by
  have hb := bounds ds
  have hl := pair_lower ds
  have hn := pair_near_le ds
  unfold PairFeasible
  split <;> omega

/-- A run of `z+1` zeros preceded by `u` isolated zeros, each followed by a separator. -/
def pairCore (r z : ℕ) : ℕ → List ℕ
  | 0 => 0 :: List.replicate z 0
  | u+1 => 0 :: (r+2) :: pairCore r z u

private theorem zero_run (z : ℕ) :
    adj (0 :: List.replicate z 0) = z + 1 ∧ two (0 :: List.replicate z 0) = z := by
  induction z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z ih =>
    rw [List.replicate_succ, adj, two, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem pairCore_spec (r z u : ℕ) :
    (pairCore r z u).length = 2*u + z + 1 ∧
    adj (pairCore r z u) = u + z + 1 ∧ two (pairCore r z u) = z := by
  induction u with
  | zero =>
    simp only [pairCore, List.length_cons, List.length_replicate, mul_zero, zero_add]
    exact ⟨trivial, zero_run z⟩
  | succ u ih =>
    simp only [pairCore, List.length_cons, adj, two, near]
    omega

/-- Padding with nonzero entries introduces no additional zero pairs. -/
def pairPad (r i j : ℕ) (ds : List ℕ) :=
  List.replicate i (r+2) ++ (List.replicate j 1 ++ ds)

theorem pairPad_spec (r i j : ℕ) (ds : List ℕ) :
    (pairPad r i j ds).length = i + j + ds.length ∧
    adj (pairPad r i j ds) = adj ds ∧ two (pairPad r i j ds) = two ds + j := by
  unfold pairPad
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, zero_add]
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [List.replicate_succ, List.cons_append, List.length_cons, adj, near, two]
      omega
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, List.length_cons, adj, near, two]
    omega

/-- If `a>0`, use one run for as many overlapping pairs as possible.
When there are more zeros, isolate each of them with a separator.
When more distance-two pairs are needed, use entries equal to one. -/
def pairWord (t a b r : ℕ) : List ℕ :=
  if a = 0 then pairPad r (t-b) b []
  else
    let u := a - (b+1)
    let z := min (a-1) b
    pairPad r (t - (b+1 + 2*u)) (b-z) (pairCore r z u)

variable {t a b : ℕ}

theorem pairWord_spec (r : ℕ) (h : PairFeasible t a b) :
    (pairWord t a b r).length = t ∧ adj (pairWord t a b r) = a ∧
    two (pairWord t a b r) = b := by
  unfold PairFeasible at h
  by_cases ha : a = 0
  · subst a
    simp only [pairWord, ite_true] at h ⊢
    have hs := pairPad_spec r (t-b) b []
    simp only [List.length_nil, adj, two] at hs
    omega
  · simp only [pairWord, ite_eq_right ha] at h ⊢
    have hc := pairCore_spec r (min (a-1) b) (a - (b+1))
    have hs := pairPad_spec r (t - (b+1 + 2*(a - (b+1)))) (b - min (a-1) b)
      (pairCore r (min (a-1) b) (a - (b+1)))
    omega

theorem realize_pair (h : PairFeasible t a b) :
    ∃ ds : List ℕ, ds.length = t ∧ adj ds = a ∧ two ds = b :=
  ⟨pairWord t a b 0, pairWord_spec 0 h⟩

theorem pair_bounds_iff :
    (∃ ds : List ℕ, ds.length = t ∧ adj ds = a ∧ two ds = b) ↔ PairFeasible t a b := by
  constructor
  · rintro ⟨ds, rfl, rfl, rfl⟩
    exact pair_bounds ds
  · exact realize_pair

/-- A free entry leaves at least one unit of slack at the upper endpoint. -/
private theorem free_upper (ds : List ℕ) (hf : ∃ d ∈ ds, 2 ≤ d) :
    two ds + near ds < ds.length ∧ (adj ds = 0 ∨ two ds + 1 < ds.length) := by
  induction ds with
  | nil => simp at hf
  | cons d ds ih =>
    match d with
    | 0 =>
      have ht : ∃ x ∈ ds, 2 ≤ x := by
        obtain ⟨x, hx, h⟩ := hf
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact ⟨x, hx, h⟩
      have hb := ih ht
      change two ds + near ds + 1 < ds.length + 1 ∧
        (adj ds + 1 = 0 ∨ two ds + near ds + 1 < ds.length + 1)
      omega
    | 1 =>
      have ht : ∃ x ∈ ds, 2 ≤ x := by
        obtain ⟨x, hx, h⟩ := hf
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact ⟨x, hx, h⟩
      have hb := ih ht
      simp only [adj, two, near, List.length_cons]
      omega
    | d+2 =>
      have hb := bounds ds
      simp only [adj, two, near, List.length_cons]
      omega

/-- At every feasible pair below the upper endpoint, the constructed list
contains the prescribed free entry, however large it is. -/
theorem pairWord_mem (r : ℕ) (h : PairFeasible t a (b+1)) :
    r+2 ∈ pairWord t a b r := by
  unfold PairFeasible at h
  by_cases ha : a = 0
  · subst a
    simp only [pairWord, ite_true, pairPad] at h ⊢
    exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  · simp only [pairWord, ite_eq_right ha, pairPad] at h ⊢
    cases hu : a - (b+1) with
    | zero =>
      exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    | succ u =>
      apply List.mem_append_right
      apply List.mem_append_right
      rw [pairCore]
      exact List.mem_cons_of_mem _ List.mem_cons_self

/-- A free gap is possible exactly below the ordinary upper endpoint.
Requiring feasibility also at `b+1` avoids a truncated subtraction at zero. -/
theorem free_pair_bounds_iff :
    (∃ ds : List ℕ, ds.length = t ∧ adj ds = a ∧ two ds = b ∧ (∃ d ∈ ds, 2 ≤ d)) ↔
      PairFeasible t a b ∧ PairFeasible t a (b+1) := by
  constructor
  · rintro ⟨ds, rfl, rfl, rfl, hf⟩
    have h := pair_bounds ds
    refine ⟨h, ?_⟩
    have hu := free_upper ds hf
    unfold PairFeasible at h ⊢
    split at h <;> split <;> omega
  · rintro ⟨h, h'⟩
    obtain ⟨h₁, h₂, h₃⟩ := pairWord_spec 0 h
    exact ⟨_, h₁, h₂, h₃, 2, pairWord_mem 0 h', le_rfl⟩

/-- An entry of size `r` forces the represented number to exceed `r`. -/
theorem pair_value_gt {p r : ℕ} (hp : 2 ≤ p) {ds : List ℕ} (hr : r ∈ ds) :
    r < value p ds := by
  induction ds with
  | nil => simp at hr
  | cons d ds ih =>
    rw [value]
    rcases List.mem_cons.mp hr with heq | hr
    · subst d
      have hpow : 2^r ≤ p^(r+1) :=
        (Nat.pow_le_pow_left hp r).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul := Nat.le_mul_of_pos_left (p^(r+1)) (value_pos p ds)
      have := Nat.lt_two_pow_self (n := r)
      omega
    · have htail := ih hr
      have hmul := Nat.le_mul_of_pos_right (value p ds) (pow_pos (by omega : 0 < p) (d+1))
      omega

private theorem bounded_without_free {p : ℕ} (hp : 2 ≤ p) (ds : List ℕ)
    (h : ¬ ∃ d ∈ ds, 2 ≤ d) : value p ds ≤ (p^2+1)^ds.length := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    have hd : d+1 ≤ 2 := by
      by_contra! hgt
      exact h ⟨d, List.mem_cons_self, by omega⟩
    have ht := ih (fun ⟨x, hx, hx'⟩ => h ⟨x, List.mem_cons_of_mem _ hx, hx'⟩)
    rw [value, List.length_cons, pow_succ (p^2+1)]
    calc
      _ ≤ value p ds * p^2 + value p ds :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)) (value_pos p ds)
      _ = value p ds * (p^2+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_right _ ht

/-- At fixed counts the represented natural numbers are unbounded exactly
when the pair is attainable with a free entry. No primality is needed. -/
theorem pair_unbounded_iff {p : ℕ} (hp : 2 ≤ p) :
    (∀ N : ℕ, ∃ ds : List ℕ, ds.length = t ∧ adj ds = a ∧ two ds = b ∧ N < value p ds) ↔
      PairFeasible t a b ∧ PairFeasible t a (b+1) := by
  constructor
  · intro h
    obtain ⟨ds, ht, ha, hb, hv⟩ := h ((p^2+1)^t)
    refine free_pair_bounds_iff.mp ⟨ds, ht, ha, hb, ?_⟩
    by_contra hf
    have hle := bounded_without_free hp ds hf
    rw [ht] at hle
    exact hv.not_ge hle
  · rintro ⟨h, h'⟩ N
    obtain ⟨ht, ha, hb⟩ := pairWord_spec N h
    have hv := pair_value_gt hp (pairWord_mem N h')
    exact ⟨_, ht, ha, hb, (by omega : N < N+2).trans hv⟩

#print axioms pair_lower
#print axioms pair_bounds
#print axioms pairCore_spec
#print axioms pairPad_spec
#print axioms pairWord_spec
#print axioms realize_pair
#print axioms pair_bounds_iff
#print axioms pairWord_mem
#print axioms free_pair_bounds_iff
#print axioms pair_value_gt
#print axioms pair_unbounded_iff

end WolstenholmeConversePrimePowers.Extension.Ones
