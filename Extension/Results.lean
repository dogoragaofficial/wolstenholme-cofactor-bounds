module

public import Extension.Hughes
public import Extension.Core

/-! The projection is identical to the one in Theorem 1 of Hughes. -/
@[expose] public section
namespace WolstenholmeConversePrimePowers.Extension

def Classified (n : ℕ) : Prop :=
  (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3

theorem classify {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p)
    (extension : ∀ m k : ℕ, m = n / p ^ n.factorization p → 211 ≤ m →
      ¬ p ∣ m → 1 ≤ k → ¬ PassesC (m * p ^ k) 1) : Classified n := by
  by_cases h140 : n / p ^ n.factorization p ≤ 140
  · exact cofactor_le_140 hp hpn h2 h140
  set k := n.factorization p with hk
  set m := n / p ^ k with hm
  have hn0 : n ≠ 0 := by
    intro h0
    rw [hm, h0, Nat.zero_div] at h2
    omega
  have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd hn0 hpn
  have hnm : n = m * p ^ k := by
    rw [hm, hk, mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hf : ¬ PassesC n 1 := by
    rw [hnm]
    by_cases h210 : m ≤ 210
    · exact Core.rejected (by omega) h210 hp hpm hk1
    exact extension m k hm (by omega) hpm hk1
  exact ⟨⟨fun h => (hf h).elim, fun h => by rw [h]; exact passesC_27173⟩,
    fun h => hf (passesC_mono (by decide) h), fun h => hf (passesC_mono (by decide) h)⟩

theorem cofactor_le_210 {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p) (h210 : n / p ^ n.factorization p ≤ 210) :
    (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3 :=
  classify hp hpn h2 (by intros; omega)

theorem cofactor_le_200 {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p) (h200 : n / p ^ n.factorization p ≤ 200) :
    (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3 :=
  cofactor_le_210 hp hpn h2 (by omega)

#print axioms cofactor_le_200
#print axioms cofactor_le_210
end WolstenholmeConversePrimePowers.Extension
