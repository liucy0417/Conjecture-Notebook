import Inc

/-!
For any draw, two further qualifying rows already cover the incidence
charge. Otherwise there are at most two four-hit rows in all, and the
lower bound for the loss is at least 13.
-/

open Finset
namespace P001
namespace Inc

theorem charge_draw (F : Family) (S : Rows) (i : Index) (D : Block) :
    26 ≤ 13 * ((S.erase i).filter fun j => 4 ≤ hits (F j) D).card + 2 * lo4 F S D := by
  let A := (S.erase i).filter fun j => 4 ≤ hits (F j) D
  change 26 ≤ 13 * A.card + 2 * lo4 F S D
  by_cases h : 2 ≤ A.card
  · omega
  have sub : four F S D ⊆ insert i A := by
    intro j hj
    obtain ⟨u,v⟩ := mem_filter.mp hj
    by_cases ji : j = i
    · exact mem_insert.mpr (Or.inl ji)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨ji,u⟩, v.ge⟩))
  have small : (four F S D).card ≤ 2 := by
    have b := (card_le_card sub).trans (card_insert_le i A)
    omega
  unfold lo4 fourLoss
  rw [ite_eq_left small]
  split <;> omega

theorem charge_pair {F : Family} {S : Rows} (i : Index) (v : valid F) (P : Block) :
    13 * 702 ≤ 13 * overlap F S i P + 2 * pairLoss F S (F i) P := by
  have h := sum_le_sum (s := extPairs (F i)) (fun Q _ =>
    charge_draw F S i ((F i \ P) ∪ Q))
  rw [sum_const, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have size : (extPairs (F i)).card = 351 := by
    unfold extPairs; rw [card_powersetCard, out_size (v i)]; decide
  rw [size] at h
  exact h

end Inc

theorem holes_loss {F : Family} {S : Rows} {i : Index} (v : valid F) (hi : i ∈ S) :
    13 * (702*(holes F S (F i)).card - ∑ P ∈ holes F S (F i), overlap F S i P) ≤
      2 * ∑ P ∈ holes F S (F i), pairLoss F S (F i) P := by
  -- The statement remains true off S. Keep the row membership for the calling interface.
  have _ := hi
  have h := sum_le_sum (s := holes F S (F i)) (fun P _ =>
    Inc.charge_pair (S := S) i v P)
  rw [sum_const, sum_add_distrib, ← mul_sum, ← mul_sum, nsmul_eq_mul, Nat.cast_id] at h
  rw [Nat.mul_sub_left_distrib]
  omega

end P001
