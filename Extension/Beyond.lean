module

public import Extension.Results
public import Extension.Extra

/-! Beyond the first contiguous interval. Gaps are explicitly excluded. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension

theorem cofactor_checked {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p) (h250 : n / p ^ n.factorization p ≤ 250)
    (hv : n / p ^ n.factorization p ∉ Extra.gaps) :
    (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3 := by
  apply classify hp hpn h2
  intro m k hm hlo hpm hk
  subst m
  exact Extra.rejected hlo h250 hv hp hpm hk

theorem cofactor_le_226 {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p) (hmax : n / p ^ n.factorization p ≤ 226) :
    (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3 := by
  apply cofactor_checked hp hpn h2 (by omega)
  have hlow : ∀ a ∈ Extra.gaps, 226 < a := by decide +kernel
  intro hv
  exact (Nat.not_lt_of_ge hmax) (hlow _ hv)

#print axioms cofactor_checked
#print axioms cofactor_le_226
end WolstenholmeConversePrimePowers.Extension
