import Low
import Pairs
import High
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace P001
variable {F : Family} {S : Rows} {B : Block}

theorem lower_sum {α : Type} (A : Finset α) (f : α → ℕ) (n : ℕ)
    (h : ∀ x ∈ A, n ≤ f x) : A.card*n ≤ ∑ x ∈ A, f x := by
  simpa using sum_le_sum (s:=A) (f:=fun _ => n) (g:=f) h

lemma many_sub (F : Family) (S : Rows) (B : Block) : many F S B ⊆ pos F S B := by
  intro x hx
  obtain ⟨h,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h, by omega⟩

lemma in_pos {x : Point} (h : x ∈ pos F S B) : x ∈ B ∧ 0 < deg F S B x :=
  mem_filter.mp h
lemma in_zero {x : Point} (h : x ∈ zeros F S B) : x ∈ B ∧ deg F S B x = 0 := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  exact ⟨h,Nat.eq_zero_of_not_pos (fun hp => h' (mem_filter.mpr ⟨h,hp⟩))⟩

lemma in_one {x : Point} (h : x ∈ pos F S B \ many F S B) :
    x ∈ B ∧ deg F S B x = 1 := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨h,hp⟩ := in_pos h
  have hh : ¬ 2 ≤ deg F S B x := fun he => h' (mem_filter.mpr ⟨h,he⟩)
  exact ⟨h,by omega⟩

lemma zero_size (F : Family) (S : Rows) (b6 : B.card = 6) :
    (zeros F S B).card = 6-(pos F S B).card := by
  unfold zeros
  rw [card_sdiff_of_subset (show pos F S B ⊆ B from filter_subset ..),b6]

lemma core_support (v : valid F) (b6 : B.card = 6) (m : mult F S B = 1 ∨ mult F S B = 2)
    {P : Block} (pp : P ∈ powersetCard 2 B)
    (he : 0 < (distRows F S B P).card) : 816 ≤ pairLoss F S B P := by
  have s16 : S.card ≤ 16 := by simpa [Index] using card_le_card (subset_univ S)
  exact (low_core v b6 pp m s16 16 s16 le_rfl).2.2.1 (hasTwo v b6 (mem_powersetCard.mp pp).2 he)

lemma loss_cross (v : valid F) (b6 : B.card = 6) (m : mult F S B = 1 ∨ mult F S B = 2) :
    (zeros F S B).card *
      (if mult F S B = 1 then 728*((pos F S B).card-(many F S B).card) + 416*(many F S B).card
       else 416*(pos F S B).card) ≤
    ∑ x ∈ pos F S B, ∑ y ∈ zeros F S B, pairLoss F S B {x,y} := by
  rw [sum_comm]
  apply lower_sum
  intro y hy
  obtain ⟨hyB,hy0⟩ := in_zero hy
  have s16 : S.card ≤ 16 := by simpa [Index] using card_le_card (subset_univ S)
  have hy' := (mem_sdiff.mp hy).2
  split
  next m1 =>
    rw [← sum_sdiff (many_sub F S B)]
    have first : (pos F S B \ many F S B).card*728 ≤
        ∑ x ∈ pos F S B \ many F S B, pairLoss F S B {x,y} := by
      apply lower_sum
      intro x hx
      obtain ⟨hxB,ho⟩ := in_one hx
      have ne : x ≠ y := fun he => hy' (he ▸ (mem_sdiff.mp hx).1)
      have pp := two_mem hxB hyB ne
      by_cases h : 0 < (distRows F S B {x,y}).card
      · exact le_trans (by decide : 728 ≤ 816) (core_support v b6 m pp h)
      · apply (low_core v b6 pp m s16 16 s16 le_rfl).2.2.2.1 _ m1
        rw [cardCover v b6 ne]; omega
    have snd : (many F S B).card*416 ≤ ∑ x ∈ many F S B, pairLoss F S B {x,y} := by
      apply lower_sum
      intro x hx
      obtain ⟨hxB,hd⟩ := mem_filter.mp hx
      have ne : x ≠ y := by intro h; subst x; omega
      apply (low_core v b6 (two_mem hxB hyB ne) m s16 16 s16 le_rfl).1
      rw [cardCover v b6 ne]; omega
    rw [card_sdiff_of_subset (many_sub F S B)] at first
    omega
  next m2 =>
    rw [Nat.mul_comm]
    apply lower_sum
    intro x hx
    obtain ⟨hxB,hx0⟩ := in_pos hx
    have ne : x ≠ y := by intro h; subst x; omega
    apply (low_core v b6 (two_mem hxB hyB ne) m s16 16 s16 le_rfl).1
    rw [cardCover v b6 ne]; omega

lemma loss_positive (v : valid F) (b6 : B.card = 6)
    (m : mult F S B = 1 ∨ mult F S B = 2) :
    let a := (pos F S B).card
    let w := (many F S B).card
    (if mult F S B = 1 then 416*(a-w).choose 2 + 1716*(a.choose 2 - (a-w).choose 2)
      else 1716*a.choose 2) ≤ ∑ p ∈ powersetCard 2 (pos F S B), pairLoss F S B p := by
  dsimp only
  let T := powersetCard 2 (pos F S B)
  let R := powersetCard 2 (pos F S B \ many F S B)
  have hs : R ⊆ T := fun p h => mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp h).1.trans sdiff_subset, (mem_powersetCard.mp h).2⟩
  have s16 : S.card ≤ 16 := by simpa [Index] using card_le_card (subset_univ S)
  have base : ∀ p ∈ T, 416 ≤ pairLoss F S B p ∧
      (p ∉ R ∨ mult F S B = 2 → 1716 ≤ pairLoss F S B p) := by
    intro p h
    obtain ⟨hp,hc⟩ := mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hc
    have hx := hp (mem_insert_self ..)
    have hy := hp (show y ∈ ({x,y}:Block) by simp)
    obtain ⟨hxB,hxd⟩ := in_pos hx
    obtain ⟨hyB,hyd⟩ := in_pos hy
    have h := low_core v b6 (two_mem hxB hyB ne) m s16 16 s16 le_rfl
    constructor
    · apply h.1; rw [cardCover v b6 ne]; omega
    · intro caseH
      apply h.2.1; rw [cardCover v b6 ne]
      rcases caseH with hn|hm
      · by_contra! h
        have mx : x ∉ many F S B := fun hh => by have := (mem_filter.mp hh).2; omega
        have my : y ∉ many F S B := fun hh => by have := (mem_filter.mp hh).2; omega
        exact hn (two_mem (mem_sdiff.mpr ⟨hx,mx⟩) (mem_sdiff.mpr ⟨hy,my⟩) ne)
      · omega
  split
  next m1 =>
    have t := lower_sum R (pairLoss F S B) 416 fun p hp => (base p (hs hp)).1
    have u := lower_sum (T \ R) (pairLoss F S B) 1716
      fun p hp => (base p (mem_sdiff.mp hp).1).2 (Or.inl (mem_sdiff.mp hp).2)
    have join := sum_sdiff (f:=pairLoss F S B) hs
    rw [card_sdiff_of_subset hs] at u
    have cr : R.card = ((pos F S B).card - (many F S B).card).choose 2 := by
      unfold R; rw [card_powersetCard,card_sdiff_of_subset (many_sub F S B)]
    rw [cr] at t u
    rw [show T.card = (pos F S B).card.choose 2 from card_powersetCard ..] at u
    rw [← join, Nat.add_comm (416*_),Nat.mul_comm 416,Nat.mul_comm 1716]
    exact Nat.add_le_add u t
  next m2 =>
    have h := lower_sum T (pairLoss F S B) 1716
      fun p hp => (base p hp).2 (Or.inr (by omega))
    rw [show T.card = _ from card_powersetCard .., Nat.mul_comm] at h
    exact h
end P001
