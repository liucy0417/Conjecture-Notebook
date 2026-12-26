import Core
open Finset
namespace P001
theorem hits_le_draw (B D : Block) : hits B D ≤ D.card :=
  card_le_card inter_subset_left

theorem count_slice (B : Block) (k : ℕ) (hk : k ≤ 6) :
    (draws.filter fun D => hits B D = k).card =
      B.card.choose k * (33 - B.card).choose (6-k) := by
  simpa [draws, card_fin] using count_hits univ B (subset_univ B) 6 k hk

theorem count_step (B : Block) (k : ℕ) (hk : k ≤ 6) :
    (draws.filter fun d => k ≤ hits B d).card =
      B.card.choose k * (33 - B.card).choose (6-k) +
      (draws.filter fun d => k+1 ≤ hits B d).card := by
  rw [← count_slice B k hk]
  have eq : (draws.filter fun d => k ≤ hits B d) =
      (draws.filter fun d => hits B d = k) ∪ (draws.filter fun d => k+1 ≤ hits B d) := by
    ext d; simp only [mem_union, mem_filter, ← and_or_left]; exact and_congr_right fun _ => by omega
  rw [eq, card_union_of_disjoint]
  exact disjoint_left.mpr fun d hd hd' => by
    have := (mem_filter.mp hd).2
    have := (mem_filter.mp hd').2
    omega

theorem high_card (B : Block) :
    (draws.filter fun d => 5 ≤ hits B d).card =
      B.card.choose 5 * (33 - B.card) + B.card.choose 6 := by
  have eq : (draws.filter fun d => 7 ≤ hits B d) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have := mem_draws.mp hd
    have := hits_le_draw B d
    omega
  rw [count_step B 5 (by decide), count_step B 6 (by decide), eq]
  simp

theorem count_atLeast (b : Block) (hb : b.card = 6 ∨ b.card = 7) :
    (draws.filter fun d => 4 ≤ hits b d).card = if b.card = 6 then 5428 else 11928 := by
  rw [count_step b 4 (by decide), high_card]
  rcases hb with hb|hb <;> rw [hb] <;> decide

theorem high_six (b : Block) (hb : b.card = 6) :
    (draws.filter fun d => 5 ≤ hits b d).card = 163 := by
  rw [high_card, hb]; decide
theorem four_six (b : Block) (hb : b.card = 6) :
    (draws.filter fun d => hits b d = 4).card = 5265 := by
  rw [count_slice b 4 (by decide),hb]; decide

theorem pair_reindex (F : Family) (S : Rows) (B : Block) (hb : B.card = 6) :
    (∑ d ∈ draws with hits B d = 4, lo4 F S d) =
    ∑ p ∈ powersetCard 2 B, pairLoss F S B p := by
  unfold draws
  rw [split_draws univ B (subset_univ _) 6 4 (by decide)]
  refine sum_bij' (fun A _ => B \ A) (fun P _ => B \ P) ?_ ?_ ?_ ?_ ?_
  · intro A h; obtain ⟨h,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset h, hb,c]⟩
  · intro P h; obtain ⟨h,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset h,hb,c]⟩
  · intro A h; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro P h; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro A h
    rw [pairLoss, Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1]
    rfl
end P001
