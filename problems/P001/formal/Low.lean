import LowMarked
open Finset
namespace P001.Low

variable {F : Family} {S : Rows} {B P : Block}

lemma cover3_free (v : valid F) (b6 : B.card = 6)
    (m : mult F S B = 1 ∨ mult F S B = 2)
    (h : 3 ≤ (cover F S (B \ P)).card) :
    (free F S B (B \ P)).card.choose 2 ≤ 325 := by
  have h0 := used_zero (S := S) v b6 (show B \ P ⊆ B from sdiff_subset)
  have small : (free F S B (B \ P)).card ≤ 26 := by
    rw [free_card b6]
    omega
  exact (Nat.choose_le_choose 2 small).trans (by decide)

lemma loss_three (v : valid F) (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B)
    (m : mult F S B = 1 ∨ mult F S B = 2)
    (h : 3 ≤ (cover F S (B \ P)).card) :
    416 ≤ pairLoss F S B P := by
  have tiny := cover3_free v b6 m h
  rw [pair_split b6 pp]
  omega

lemma loss_four (v : valid F) (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B)
    (m : mult F S B = 1 ∨ mult F S B = 2)
    (h : 4 ≤ (cover F S (B \ P)).card) :
    1716 ≤ pairLoss F S B P := by
  have tiny := cover3_free v b6 m (show 3 ≤ (cover F S (B \ P)).card by omega)
  have rate : 4 * (powersetCard 2 (free F S B (B \ P))).card ≤
      ∑ Q ∈ powersetCard 2 (free F S B (B \ P)), lo4 F S ((B \ P) ∪ Q) := by
    apply sum_lower
    intro Q _
    apply loss_ge_four
    intro hz
    exact h.trans (card_le_card (cover_four (core_card b6 pp) hz))
  rw [card_powersetCard] at rate
  rw [pair_split b6 pp]
  omega

lemma loss_two_used (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B)
    (h : 2 ≤ (used F S B (B \ P)).card) :
    816 ≤ pairLoss F S B P := by
  have small : (free F S B (B \ P)).card ≤ 25 := by
    rw [free_card b6]
    omega
  have tiny : (free F S B (B \ P)).card.choose 2 ≤ 300 :=
    (Nat.choose_le_choose 2 small).trans (by decide)
  rw [pair_split b6 pp]
  omega

/-- The full two-cover estimate, using the actual row count before padding. -/
lemma two_cover_loss (v : valid F) (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B)
    (hc : (cover F S (B \ P)).card = 2) :
    ∃ x : Fin 28, Parity.pairLow (free F S B (B \ P)).card (6 * (S.card-2)) x.val ≤
      pairLoss F S B P := by
  let A := B \ P
  let V := free F S B A
  let X := V \ marked F S A V
  have vx : X.card ≤ V.card := card_le_card sdiff_subset
  have vo : V.card ≤ 27 := by
    change (free F S B A).card ≤ 27
    rw [free_card b6]
    omega
  refine ⟨⟨X.card,by omega⟩, ?_⟩
  have av : Disjoint A V := disj (B := B) sdiff_subset sdiff_subset
  have bound := free_loss v (core_card b6 pp) av hc
  rw [pair_split b6 pp]
  unfold Parity.pairLow Parity.C
  simp only [← Nat.choose_two_right]
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left bound _

lemma lower_single {v x s : ℕ} (hv : v = 26) (hx : x < 28) (hs : s ≤ 16) :
    728 ≤ Parity.pairLow v (6*(s-2)) x := by
  subst v
  have h := (Parity.twoCovers ⟨x,hx⟩).2.2.2
  change 728 ≤ Parity.pairLow 26 84 x at h
  unfold Parity.pairLow at *
  omega

lemma lower_double {v x t s : ℕ} (hv : v = 27) (hx : x < 28)
    (ts : t ≤ s) (s16 : s ≤ 16) :
    Parity.cst s ≤ Parity.pairLow v (6*(t-2)) x := by
  subst v
  have h : 816 ≤ Parity.pairLow 27 12 x ∧ 684 ≤ Parity.pairLow 27 30 x ∧
      364 ≤ Parity.pairLow 27 84 x ∧ 728 ≤ Parity.pairLow 26 84 x :=
    Parity.twoCovers ⟨x,hx⟩
  unfold Parity.cst
  unfold Parity.pairLow at *
  split_ifs <;> omega

lemma loss_one_copy (v : valid F) (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B)
    (hs : S.card ≤ 16) (hc : (cover F S (B \ P)).card = 2) (hm : mult F S B = 1) :
    728 ≤ pairLoss F S B P := by
  by_cases u2 : 2 ≤ (used F S B (B \ P)).card
  · exact le_trans (by decide : 728 ≤ 816) (loss_two_used b6 pp u2)
  have hu := used_zero (S := S) v b6 (show B \ P ⊆ B from sdiff_subset)
  have hv : (free F S B (B \ P)).card = 26 := by
    rw [free_card b6]
    omega
  obtain ⟨x,hx⟩ := two_cover_loss v b6 pp hc
  exact le_trans (lower_single hv x.isLt hs) hx

lemma loss_double_copy (v : valid F) (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B)
    {s : ℕ} (sz : S.card ≤ s) (s16 : s ≤ 16)
    (hc : (cover F S (B \ P)).card = 2) (hm : mult F S B = 2) :
    Parity.cst s ≤ pairLoss F S B P := by
  have hu := used_zero (S := S) v b6 (show B \ P ⊆ B from sdiff_subset)
  have hv : (free F S B (B \ P)).card = 27 := by
    rw [free_card b6, hu.mpr (hc.trans hm.symm)]
  obtain ⟨x,hx⟩ := two_cover_loss v b6 pp hc
  exact le_trans (lower_double hv x.isLt sz s16) hx

end P001.Low

namespace P001

/-- Fixed-core loss bounds. The last two conclusions require exactly two covers. -/
theorem low_core {F : Family} {S : Rows} {B P : Block}
    (v : valid F) (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B)
    (m : mult F S B = 1 ∨ mult F S B = 2) (hs : S.card ≤ 16)
    (s : ℕ) (sz : S.card ≤ s) (s16 : s ≤ 16) :
    let c := (S.filter fun j => B \ P ⊆ F j).card
    let u := ((S.filter fun j => B \ P ⊆ F j).biUnion fun j => F j \ B).card
    (3 ≤ c → 416 ≤ pairLoss F S B P) ∧
    (4 ≤ c → 1716 ≤ pairLoss F S B P) ∧
    (2 ≤ u → 816 ≤ pairLoss F S B P) ∧
    (c = 2 → mult F S B = 1 → 728 ≤ pairLoss F S B P) ∧
    (c = 2 → mult F S B = 2 → Parity.cst s ≤ pairLoss F S B P) := by
  exact ⟨Low.loss_three v b6 pp m, Low.loss_four v b6 pp m,
    Low.loss_two_used b6 pp, Low.loss_one_copy v b6 pp hs, Low.loss_double_copy v b6 pp sz s16⟩

#print axioms P001.low_core
end P001
