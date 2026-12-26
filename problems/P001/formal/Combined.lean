import GroupLoss
import HighRigid
import Holes
import Graph
import Budget

open Finset
namespace P001
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {F : Family} {B : Block} {S : Rows} {i : Index}

lemma choose_C (n : ℕ) : n.choose 2 = Parity.C n := Nat.choose_two_right _

lemma pos_sub (F : Family) (S : Rows) (B : Block) : pos F S B ⊆ B := filter_subset ..
lemma edge_sub (F : Family) (S : Rows) (B : Block) :
    edges F S B ⊆ powersetCard 2 (zeros F S B) := filter_subset ..

lemma from_zeros {P : Block} (hp : P ∈ powersetCard 2 (zeros F S B)) :
    P ∈ powersetCard 2 B :=
  mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans sdiff_subset,(mem_powersetCard.mp hp).2⟩

lemma zero_d (v : valid F) (b6 : B.card = 6) (m : mult F S B = 2)
    (s : ℕ) (hs : S.card ≤ s) (s16 : s ≤ 16) :
    (zeros F S B).card.choose 2 * Parity.cst s ≤
    ∑ P ∈ powersetCard 2 (zeros F S B), pairLoss F S B P := by
  rw [← card_powersetCard]
  apply lower_sum
  intro P hp
  have pp := from_zeros hp
  by_cases he : 0 < (distRows F S B P).card
  · have t : Parity.cst s ≤ 816 := by unfold Parity.cst; split_ifs <;> omega
    exact t.trans (core_support v b6 (Or.inr m) pp he)
  apply (low_core v b6 pp (Or.inr m) (hs.trans s16) s hs s16).2.2.2.2 _ m
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc
  rw [cardCover v b6 hne,(in_zero (sub (mem_insert_self ..))).2,
    (in_zero (sub (show y ∈ ({x,y}:Block) by simp))).2]
  omega

lemma zero_s (v : valid F) (hi : i ∈ S) (m : mult F S (F i) = 1)
    (s : ℕ) (hs : S.card ≤ s) :
    let a := (pos F S (F i)).card
    let w := (many F S (F i)).card
    let n := (zeros F S (F i)).card
    let r := (edges F S (F i)).card
    let k := (holes F S (F i)).card
    let j := 2 * (2*r*k/n)
    let I := 26*k*(a+w)+50*j+r*k+(s-1-(a+w)-r)*Parity.other k (max (2*n-4) (n-1))
    a+w+r < s ∧ 2*816*r + 13*(702*k - I) ≤
      2 * ∑ P ∈ powersetCard 2 (zeros F S (F i)), pairLoss F S (F i) P := by
  dsimp only
  have he := edge_sub F S (F i)
  have hc := Graph.adjacency he (holes F S (F i)) rfl
  obtain ⟨fit,ov⟩ := incidence v hi m s hs hc
  refine ⟨fit,?_⟩
  have te := lower_sum (edges F S (F i)) (pairLoss F S (F i)) 816 (by
    intro P hp
    exact core_support v (v i) (Or.inl m) (from_zeros (he hp)) (mem_filter.mp hp).2)
  have th := holes_loss v hi
  rw [← sum_sdiff he]
  conv_rhs => rw [Nat.mul_add, Nat.add_comm]
  apply Nat.add_le_add
  · rw [Nat.mul_assoc, Nat.mul_comm 816]; exact Nat.mul_le_mul_left 2 te
  · exact le_trans (Nat.mul_le_mul_left 13 (Nat.sub_le_sub_left ov _)) th

lemma double_bound (v : valid F) (b6 : B.card = 6) (m : mult F S B = 2)
    (s : ℕ) (hs : S.card ≤ s) (s16 : s ≤ 16) :
    7 * Parity.duplicate s (pos F S B).card ≤ rowLoss F S B := by
  have u := (high_core v b6 (Or.inr m) (fun _ hp =>
    (low_core v b6 hp (Or.inr m) (hs.trans s16) s hs s16).2.2.1)).1
  have t := loss_positive v b6 (Or.inr m)
  have c := loss_cross v b6 (Or.inr m)
  have z := zero_d v b6 m s hs s16
  have ne : mult F S B ≠ 1 := by omega
  simp only [ite_eq_right ne,zero_size F S b6,choose_C] at t c u z
  unfold Parity.duplicate rowLoss
  rw [pair_partition (pos_sub F S B)]
  unfold zeros at z c
  rw [Nat.mul_left_comm (6 - _) 416, Nat.mul_comm (6 - _)] at c
  omega
end P001
