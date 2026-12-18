module

public import Extension.Weight
public import Extension.Ones

/-! Relate the gap list, read from the lowest digit, to the inductive word. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension.Weight

/-- The distance between the bottom and top nonzero positions. -/
def gapSpan (ds : List ℕ) : ℕ := (ds.map Nat.succ).sum

private theorem span_snoc (ds : List ℕ) (g : ℕ) :
    gapSpan (ds ++ [g]) = gapSpan ds + (g+1) := by
  simp [gapSpan]

private theorem value_snoc (p : ℕ) (ds : List ℕ) (g : ℕ) :
    Ones.value p (ds ++ [g]) = p^(gapSpan ds + (g+1)) + Ones.value p ds := by
  induction ds with
  | nil => simp [gapSpan, Ones.value]
  | cons i ds ih =>
    have he : gapSpan ds + (g+1) + (i+1) = gapSpan (i :: ds) + (g+1) := by
      simp only [gapSpan, List.map_cons, List.sum_cons]
      omega
    rw [List.cons_append, Ones.value, ih, add_mul, ← pow_add, he, add_assoc, Ones.value]

theorem word_at_span (p : ℕ) (ds : List ℕ) (k : ℕ) :
    Word p k ds.length (k + gapSpan ds) (Ones.value p ds * p^k) := by
  induction ds using List.reverseRecOn with
  | nil => simpa [gapSpan, Ones.value] using (Word.start (p := p) (k := k))
  | append_singleton ds g ih =>
    rw [List.length_append, List.length_singleton, span_snoc, value_snoc, add_mul,
      ← pow_add, show gapSpan ds + (g+1) + k = k + gapSpan ds + (g+1) by omega,
      ← add_assoc k]
    exact ih.step (by omega)

theorem Word.top {p k t d x : ℕ} (h : Word p k t d x) (hp : p.Prime) (hp3 : 3 ≤ p) :
    Nat.log p x = d := by
  obtain ⟨hl, hu, -⟩ := h.bounds hp hp3
  apply Nat.log_eq_of_pow_le_of_lt_pow hl
  rw [pow_succ]
  nlinarith

theorem word_of_value {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ds : List ℕ) (k : ℕ) :
    ∃ d : ℕ, Word p k ds.length d (Ones.value p ds * p^k) := by
  have hw := word_at_span p ds k
  refine ⟨Nat.log p (Ones.value p ds * p^k), ?_⟩
  rw [hw.top hp hp3]
  exact hw

theorem Word.value {p k t d x : ℕ} (h : Word p k t d x) :
    ∃ ds : List ℕ, ds.length = t ∧ x = Ones.value p ds * p^k ∧ d = k + gapSpan ds := by
  induction h with
  | start => exact ⟨[], by simp [Ones.value, gapSpan]⟩
  | @step t d x g h hg ih =>
    obtain ⟨ds, hl, hx, hd⟩ := ih
    refine ⟨ds ++ [g-1], by simp [hl], ?_, ?_⟩
    · rw [value_snoc, add_mul, ← pow_add, ← hx,
        show gapSpan ds + (g-1+1) + k = d+g by omega]
    · rw [span_snoc]
      omega

end WolstenholmeConversePrimePowers.Extension.Weight

#print axioms WolstenholmeConversePrimePowers.Extension.Weight.word_of_value
#print axioms WolstenholmeConversePrimePowers.Extension.Weight.Word.value
