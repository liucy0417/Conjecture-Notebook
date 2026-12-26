import Low
import Pairs
import Shape
open Finset
namespace P001

/-- Equality in the single-copy bound forces the common external point.
    Any exceptional pair would lose at least 400 extra, not just 120. -/
theorem pair_small {F : Family} {S : Rows} {B : Block}
    (v : valid F) (b6 : B.card = 6) (mb : mult F S B = 1)
    (ha : (pos F S B).card = 6) (small : rowLoss F S B ≤ 7*10272) :
    ∀ p ∈ powersetCard 2 B, pairLoss F S B p < 816 := by
  have s16 : S.card ≤ 16 := by simpa [Index] using card_le_card (subset_univ S)
  have cover : ∀ p ∈ powersetCard 2 B,
      2 ≤ ((S.filter fun i => B \ p ⊆ F i).biUnion fun i => F i \ B).card →
        816 ≤ pairLoss F S B p :=
    fun p hp => (low_core v b6 hp (Or.inl mb) s16 16 s16 le_rfl).2.2.1
  have base := (high_core v b6 (Or.inl mb) cover).1
  rw [ite_eq_left mb,ha] at base
  have hpos : pos F S B = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have low : ∀ p ∈ powersetCard 2 B, 416 ≤ pairLoss F S B p := by
    intro p hp
    apply (low_core v b6 hp (Or.inl mb) s16 16 s16 le_rfl).1
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hp
    obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc
    have hx : x ∈ pos F S B := by rw [hpos]; exact hsub (mem_insert_self ..)
    have hy : y ∈ pos F S B := by rw [hpos]; exact hsub (by simp)
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    rw [cardCover v b6 hne]
    omega
  intro p hp
  have hr := sum_le_sum (s := (powersetCard 2 B).erase p)
    (f := fun _ => 416) (g := pairLoss F S B)
    (fun q hq => low q (mem_of_mem_erase hq))
  rw [sum_const_nat (m := 416) (fun _ _ => rfl),card_erase_of_mem hp,card_powersetCard,b6] at hr
  change 14 * 416 ≤ _ at hr
  have hs : 14 * 416 + pairLoss F S B p ≤ ∑ q ∈ powersetCard 2 B, pairLoss F S B q := by
    rw [← sum_erase_add _ _ hp]
    exact Nat.add_le_add_right hr _
  change 7 * (648*6 + 24) ≤ highLoss F S B at base
  have numeric := (Nat.add_le_add base (Nat.mul_le_mul_left 7 hs)).trans small
  omega

theorem rigid_local {F : Family} {S : Rows} {B : Block}
    (v : valid F) (b6 : B.card = 6) (mb : mult F S B = 1)
    (ha : (pos F S B).card = 6) (small : rowLoss F S B ≤ 7*10272) :
    ∃ U : Block, U.card = 7 ∧ ∀ x ∈ U, U.erase x ∈ S.image F := by
  have s16 : S.card ≤ 16 := by simpa [Index] using card_le_card (subset_univ S)
  have cover : ∀ p ∈ powersetCard 2 B,
      2 ≤ ((S.filter fun i => B \ p ⊆ F i).biUnion fun i => F i \ B).card →
        816 ≤ pairLoss F S B p :=
    fun p hp => (low_core v b6 hp (Or.inl mb) s16 16 s16 le_rfl).2.2.1
  apply swaps_structure b6 mb
  exact all_swaps v b6 ha cover (pair_small v b6 mb ha small)

end P001
