import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases


open Finset
namespace P001
abbrev Point := Fin 33
abbrev Block := Finset Point
abbrev Index := Fin 16
abbrev Family := Index → Block
def draws : Finset Block := powersetCard 6 univ
def hits (b d : Block) := (d ∩ b).card
def four (F : Family) (S : Finset Index) (d : Block) :=
  S.filter (fun i => hits (F i) d = 4)
def high (F : Family) (S : Finset Index) (d : Block) :=
  S.filter (fun i => hits (F i) d ≥ 5)
def weight (z y : ℕ) := if z ≥ 1 ∨ y ≥ 3 then 16 else y
def score (F : Family) (S : Finset Index) (d : Block) :=
  weight (high F S d).card (four F S d).card
def total (F : Family) (S : Finset Index) := ∑ d ∈ draws, score F S d

def favorable (F : Family) (d : Block) (j : Index) : Prop :=
  (∃ i, hits (F i) d ≥ 5) ∨ (four F univ d).card ≥ 3 ∨ hits (F j) d = 4
instance (F : Family) (d : Block) (j : Index) : Decidable (favorable F d j) := by
  unfold favorable; infer_instance
def outcomes (F : Family) :=
  ((draws ×ˢ (univ : Finset Index)).filter fun q => favorable F q.1 q.2).card

theorem mem_draws {d : Block} : d ∈ draws ↔ d.card = 6 := by
  simp [draws, mem_powersetCard]

theorem sum_count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by
  rw [← sum_filter]; simp

theorem to_score (F : Family) (d : Block) :
    ((univ : Finset Index).filter (favorable F d)).card = score F univ d := by
  have hz : ((high F univ d).card ≥ 1) ↔ ∃ i, hits (F i) d ≥ 5 := by
    change 0 < _ ↔ _
    simp [Finset.card_pos, Finset.Nonempty, high]
  unfold score weight
  simp only [hz]
  by_cases h : (∃ i, hits (F i) d ≥ 5) ∨ (four F univ d).card ≥ 3
  · rw [ite_eq_left h]
    have eq : (univ.filter (favorable F d)) = univ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, favorable, iff_true]
      exact h.elim Or.inl (fun hh => Or.inr (Or.inl hh))
    rw [eq, card_fin]
  · rw [ite_eq_right h]
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, favorable]
    have : j ∈ four F univ d ↔ hits (F j) d = 4 := by simp [four]
    tauto

theorem outcomes_total (F : Family) : outcomes F = total F univ := by
  unfold outcomes total
  rw [← sum_count, sum_product]
  exact sum_congr rfl fun d _ => by rw [sum_count]; exact to_score F d

-- Partition a fixed-size draw into its inside and outside parts.
theorem split_draws (U b : Block) (hb : b ⊆ U) (m k : ℕ) (hk : k ≤ m)
    (f : Block → ℕ) :
    (∑ d ∈ powersetCard m U with hits b d = k, f d) =
      ∑ v ∈ powersetCard k b, ∑ w ∈ powersetCard (m-k) (U \ b), f (v ∪ w) := by
  rw [← sum_product' ]
  apply sum_bij' (fun d _ => (d ∩ b, d \ b)) (fun p _ => p.1 ∪ p.2)
  · intro d h
    obtain ⟨hin, he⟩ := mem_filter.mp h
    have h := mem_powersetCard.mp hin
    unfold hits at he
    have hc := card_sdiff_add_card_inter d b
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff h.1 (Subset.refl _), by dsimp; omega⟩⟩
  · rintro ⟨v,w⟩ h
    simp only [mem_product, mem_powersetCard] at h
    have dw : Disjoint w b := disjoint_left.mpr fun x hw hx => (mem_sdiff.mp (h.2.1 hw)).2 hx
    have dv : Disjoint v w := (dw.mono_right h.1.1).symm
    have he : (v ∪ w) ∩ b = v := by
      ext x; simp only [mem_inter, mem_union]; have := @h.1.1 x
      have := @disjoint_left.mp dw x; tauto
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨union_subset (h.1.1.trans hb) (h.2.1.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint dv]; omega
    · unfold hits; rw [he,h.1.2]
  · intro d h
    ext x; simp
  · rintro ⟨v,w⟩ h
    simp only [mem_product, mem_powersetCard] at h
    apply Prod.ext
    all_goals
      ext x
      have hv := @h.1.1 x
      have hw : x ∈ w → x ∉ b := fun hx => (mem_sdiff.mp (h.2.1 hx)).2
      simp only [mem_inter, mem_union, mem_sdiff]
      tauto
  · intro d h; congr 1; ext x; simp

theorem count_hits (U b : Block) (hb : b ⊆ U) (m k : ℕ) (hk : k ≤ m) :
    ((powersetCard m U).filter fun d => hits b d = k).card =
      b.card.choose k * (U.card - b.card).choose (m-k) := by
  simpa [card_powersetCard, card_sdiff_of_subset hb] using split_draws U b hb m k hk (fun _ => 1)
end P001
