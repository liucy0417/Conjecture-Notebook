import Core
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The incidence bound for a singleton row.

We transpose the sum over missing pairs and exterior draws to a sum over
other indexed rows. For each such row the number of deleted positions fixes
its bound. Two deletions contribute at most 51 per incident missing pair
and 1 per disjoint missing pair, hence 50 times the incident count plus k.
We select one or two representatives at every positive position and one
per edge. The final argument uses only the given graph estimate hJ.
-/

/- Count the exterior pairs for one missing pair P and one further indexed block T. -/
open Finset
namespace P001.Inc

def count (B P T : Block) :=
  ((extPairs B).filter fun Q => 4 ≤ hits T ((B \ P) ∪ Q)).card

def perRow (B : Block) (H : Finset Block) (T : Block) := ∑ P ∈ H, count B P T

def touch (H : Finset Block) (R : Block) :=
  (H.filter fun P => (P ∩ R).card = 1).card

theorem exterior_size {B T : Block} (hB : B.card = 6) (hT : T.card = 6) :
    (T \ B).card = (B \ T).card := by
  have a := card_sdiff_add_card_inter T B
  have b := card_sdiff_add_card_inter B T
  rw [inter_comm] at a
  omega

theorem out_size {B : Block} (hB : B.card = 6) : (outside B).card = 27 := by
  unfold outside
  rw [card_sdiff_of_subset (subset_univ _), card_fin, hB]

theorem out_sub (B T : Block) : T \ B ⊆ outside B := by
  exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)

theorem split_hits {B P T Q : Block} (hB : B.card = 6) (hP : P ⊆ B)
    (hQ : Q ∈ extPairs B) :
    hits T ((B \ P) ∪ Q) = 6 - (P ∪ (B \ T)).card + hits (T \ B) Q := by
  have oq := (mem_powersetCard.mp hQ).1
  have nq : ∀ x ∈ Q, x ∉ B := fun _ hx => (mem_sdiff.mp (oq hx)).2
  have he : ((B \ P) ∪ Q) ∩ T = (B \ (P ∪ (B \ T))) ∪ (Q ∩ (T \ B)) := by
    ext x
    have nx := nq x
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  have dis : Disjoint (B \ (P ∪ (B \ T))) (Q ∩ (T \ B)) :=
    disjoint_left.mpr fun x h g => nq x (mem_inter.mp g).1 (mem_sdiff.mp h).1
  unfold hits
  rw [he, card_union_of_disjoint dis, card_sdiff_of_subset (union_subset hP sdiff_subset), hB]

theorem count_three {B P T : Block} (hB : B.card = 6) (hT : T.card = 6)
    (hP : P ⊆ B) (hd : 3 ≤ (P ∪ (B \ T)).card) :
    count B P T ≤ 351 - (27 - (B \ T).card).choose 2 := by
  have c := count_hits (outside B) (T \ B) (out_sub B T) 2 0 (by decide)
  rw [out_size hB, exterior_size hB hT, Nat.choose_zero_right, one_mul, Nat.sub_zero] at c
  have d := card_filter_add_card_filter_not (s := extPairs B) (fun Q => hits (T \ B) Q = 0)
  have size : (extPairs B).card = 351 := by
    unfold extPairs; rw [card_powersetCard, out_size hB]; decide
  change ((extPairs B).filter fun Q => hits (T \ B) Q = 0).card = _ at c
  rw [c, size] at d
  have le : count B P T ≤ ((extPairs B).filter fun Q => ¬ hits (T \ B) Q = 0).card := by
    apply card_le_card
    intro Q h
    obtain ⟨hq, hx⟩ := mem_filter.mp h
    rw [split_hits hB hP hq] at hx
    exact mem_filter.mpr ⟨hq, by omega⟩
  rw [← d, Nat.add_sub_cancel_left]
  exact le

theorem count_four {B P T : Block} (hB : B.card = 6) (hT : T.card = 6)
    (hP : P ⊆ B) (hd : 4 ≤ (P ∪ (B \ T)).card) :
    count B P T ≤ (B \ T).card.choose 2 := by
  have c := count_hits (outside B) (T \ B) (out_sub B T) 2 2 (by decide)
  rw [exterior_size hB hT, Nat.sub_self, Nat.choose_zero_right, mul_one] at c
  rw [← c]
  apply card_le_card
  intro Q h
  obtain ⟨hq, hx⟩ := mem_filter.mp h
  rw [split_hits hB hP hq] at hx
  have b : hits (T \ B) Q ≤ Q.card := card_le_card inter_subset_left
  have y := (mem_powersetCard.mp hq).2
  exact mem_filter.mpr ⟨hq, by omega⟩

theorem count_five {B P T : Block} (hB : B.card = 6)
    (hP : P ⊆ B) (hd : 5 ≤ (P ∪ (B \ T)).card) :
    count B P T = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro Q h
  obtain ⟨hq, hx⟩ := mem_filter.mp h
  rw [split_hits hB hP hq] at hx
  have b : hits (T \ B) Q ≤ Q.card := card_le_card inter_subset_left
  have y := (mem_powersetCard.mp hq).2
  omega

/- Per-index bounds and their common majorant. -/

theorem one {B T : Block} {H : Finset Block} (hB : B.card = 6) (hT : T.card = 6)
    (hH : H ⊆ powersetCard 2 B) (hR : (B \ T).card = 1)
    (hn : ∀ P ∈ H, Disjoint P (B \ T)) :
    perRow B H T ≤ 26 * H.card := by
  have l : ∀ P ∈ H, count B P T ≤ 26 := by
    intro P hp
    obtain ⟨h, e⟩ := mem_powersetCard.mp (hH hp)
    have d : 3 ≤ (P ∪ (B \ T)).card := by
      rw [card_union_of_disjoint (hn P hp), hR, e]
    have t := count_three hB hT h d
    rw [hR] at t
    exact t.trans (by decide)
  unfold perRow
  simpa [Nat.mul_comm] using sum_le_card_nsmul H (fun P => count B P T) 26 l

theorem two {B T : Block} {H : Finset Block} (hB : B.card = 6) (hT : T.card = 6)
    (hH : H ⊆ powersetCard 2 B) (hR : (B \ T).card = 2) (hn : B \ T ∉ H) :
    perRow B H T ≤ 50 * touch H (B \ T) + H.card := by
  have l : ∀ P ∈ H, count B P T ≤
      50 * (if (P ∩ (B \ T)).card = 1 then 1 else 0) + 1 := by
    intro P hp
    obtain ⟨h, e⟩ := mem_powersetCard.mp (hH hp)
    have d : 3 ≤ (P ∪ (B \ T)).card := by
      by_contra! u
      have eq : P = P ∪ (B \ T) := eq_of_subset_of_card_le subset_union_left (by omega)
      have eq' : B \ T = P ∪ (B \ T) := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hn ((eq.trans eq'.symm) ▸ hp)
    split
    · have t := count_three hB hT h d
      rw [hR] at t
      exact t.trans (by decide)
    · rename_i e0
      have dc := card_union_add_card_inter P (B \ T)
      have t := count_four hB hT h (by omega)
      rw [hR] at t
      exact t.trans (by decide)
  unfold perRow touch
  refine (sum_le_sum l).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_count]
  simp

theorem three {B T : Block} {H : Finset Block} (hB : B.card = 6) (hT : T.card = 6)
    (hH : H ⊆ powersetCard 2 B) (hR : (B \ T).card = 3) :
    perRow B H T ≤ 72 * min H.card 3 + 3 * H.card := by
  have l : ∀ P ∈ H, count B P T ≤ 72 * (if P ⊆ B \ T then 1 else 0) + 3 := by
    intro P hp
    obtain ⟨h, e⟩ := mem_powersetCard.mp (hH hp)
    have d : 3 ≤ (P ∪ (B \ T)).card := hR ▸ card_le_card subset_union_right
    split
    · have t := count_three hB hT h d
      rw [hR] at t
      exact t.trans (by decide)
    · rename_i no
      have d' : 4 ≤ (P ∪ (B \ T)).card := by
        by_contra! u
        have q : B \ T = P ∪ (B \ T) :=
          eq_of_subset_of_card_le subset_union_right (by omega)
        exact no (union_eq_right.mp q.symm)
      have t := count_four hB hT h d'
      rw [hR] at t
      exact t.trans (by decide)
  have w : (H.filter fun P => P ⊆ B \ T).card ≤ min H.card 3 := by
    apply le_min (card_filter_le _ _)
    have w' : (H.filter fun P => P ⊆ B \ T) ⊆ powersetCard 2 (B \ T) := by
      intro P hp
      obtain ⟨g, sub⟩ := mem_filter.mp hp
      exact mem_powersetCard.mpr ⟨sub, (mem_powersetCard.mp (hH g)).2⟩
    apply (card_le_card w').trans
    rw [card_powersetCard, hR]
    decide
  unfold perRow
  refine (sum_le_sum l).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_count, sum_const, nsmul_eq_mul, Nat.mul_comm _ 3]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 72 w) _

theorem four_plus {B T : Block} {H : Finset Block} (hB : B.card = 6) (hT : T.card = 6)
    (hH : H ⊆ powersetCard 2 B) (hR : 4 ≤ (B \ T).card) :
    perRow B H T ≤ 26 * H.card := by
  have l : ∀ P ∈ H, count B P T ≤ 26 := by
    intro P hp
    obtain ⟨h, _⟩ := mem_powersetCard.mp (hH hp)
    have kr : (B \ T).card ≤ (P ∪ (B \ T)).card := card_le_card subset_union_right
    by_cases f : (B \ T).card = 4
    · have t := count_four hB hT h (hR.trans kr)
      rw [f] at t
      exact t.trans (by decide)
    · rw [count_five hB h (by omega)]
      decide
  unfold perRow
  simpa [Nat.mul_comm] using sum_le_card_nsmul H (fun P => count B P T) 26 l

theorem touch_le {Z R : Block} {H : Finset Block} (h : H ⊆ powersetCard 2 Z)
    (hR : R.card = 2) :
    touch H R ≤ min H.card (max (2 * Z.card - 4) (Z.card - 1)) := by
  apply le_min (card_filter_le _ _)
  have s : (H.filter fun P => (P ∩ R).card = 1) ⊆
      ((powersetCard 2 Z).filter fun P => hits (R ∩ Z) P = 1) := by
    intro P hp
    obtain ⟨p,e⟩ := mem_filter.mp hp
    have pz := (mem_powersetCard.mp (h p)).1
    have eq : P ∩ (R ∩ Z) = P ∩ R := by
      rw [← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans pz)]
    exact mem_filter.mpr ⟨h p, by unfold hits; rw [eq,e]⟩
  refine (card_le_card s).trans ?_
  rw [count_hits _ _ inter_subset_right 2 1 (by decide), Nat.choose_one_right]
  change (R ∩ Z).card * (Z.card - (R ∩ Z).card).choose 1 ≤ _
  rw [Nat.choose_one_right]
  have le : (R ∩ Z).card ≤ R.card := card_le_card inter_subset_left
  have zz : (R ∩ Z).card = 0 ∨ (R ∩ Z).card = 1 ∨ (R ∩ Z).card = 2 := by omega
  rcases zz with x|x|x <;> rw [x] <;> omega

/- Select indexed copies without assuming distinct blocks.  Different deletion
   sets give disjoint buckets, even when a bucket contains repeated rows. -/

theorem chooseRows {α : Type} (D : Finset α) (bucket : α → Rows) (quota cost : α → ℕ)
    (f : Index → ℕ)
    (enough : ∀ x ∈ D, quota x ≤ (bucket x).card)
    (unique : ∀ x ∈ D, ∀ y ∈ D, ∀ j ∈ bucket x, j ∈ bucket y → x = y)
    (pay : ∀ x ∈ D, ∀ j ∈ bucket x, f j ≤ cost x) :
    ∃ A : Rows, (∀ j ∈ A, ∃ x ∈ D, j ∈ bucket x) ∧
      A.card = ∑ x ∈ D, quota x ∧
      (∑ j ∈ A, f j) ≤ ∑ x ∈ D, quota x * cost x := by
  classical
  have sel : ∀ x, ∃ K : Rows, x ∈ D → K ⊆ bucket x ∧ K.card = quota x := by
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨K,a,b⟩ := exists_subset_card_eq (enough x hx)
      exact ⟨K,fun _ => ⟨a,b⟩⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  obtain ⟨pick, hp⟩ := Classical.skolem.mp sel
  have pd : (↑D : Set α).PairwiseDisjoint pick := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun j a b =>
      ne (unique x hx y hy j ((hp x hx).1 a) ((hp y hy).1 b))
  refine ⟨D.biUnion pick, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    exact ⟨x,hx,(hp x hx).1 hj⟩
  · rw [card_biUnion pd]
    exact sum_congr rfl fun x hx => (hp x hx).2
  · rw [sum_biUnion pd]
    apply sum_le_sum
    intro x hx
    rw [← (hp x hx).2]
    simpa using sum_le_card_nsmul (pick x) f (cost x) (fun j hj => pay x hx j ((hp x hx).1 hj))

theorem rearrange (F : Family) (S : Rows) (i : Index) (H : Finset Block) :
    (∑ P ∈ H, overlap F S i P) =
    ∑ j ∈ S.erase i, perRow (F i) H (F j) := by
  unfold overlap perRow count
  rw [sum_comm (s := S.erase i)]
  apply sum_congr rfl
  intro P _
  simp_rw [← sum_count]
  rw [sum_comm]

theorem hole_subset {F : Family} {S : Rows} {B : Block} :
    holes F S B ⊆ powersetCard 2 B := by
  intro P hp
  obtain ⟨p, e⟩ := mem_powersetCard.mp (mem_sdiff.mp hp).1
  exact mem_powersetCard.mpr ⟨p.trans sdiff_subset, e⟩

theorem edge_card {F : Family} {S : Rows} {B R : Block} (he : R ∈ edges F S B) :
    R.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2

theorem hole_disj {F : Family} {S : Rows} {B P : Block} {x : Point}
    (hx : x ∈ pos F S B) (hp : P ∈ holes F S B) :
    Disjoint P ({x} : Block) := by
  apply disjoint_left.mpr
  intro y hy h
  have hz := (mem_powersetCard.mp (mem_sdiff.mp hp).1).1 hy
  exact (mem_sdiff.mp hz).2 ((mem_singleton.mp h).symm ▸ hx)

theorem no_hole {F : Family} {S : Rows} {B : Block} {j : Index} (hj : j ∈ S) :
    B \ F j ∉ holes F S B := by
  intro h
  obtain ⟨z,ne⟩ := mem_sdiff.mp h
  exact ne (mem_filter.mpr ⟨z, card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩⟩)

theorem one_cost {F : Family} {S : Rows} {B : Block} {j : Index} {x : Point}
    (v : valid F) (hB : B.card = 6) (hx : x ∈ pos F S B)
    (h : B \ F j = {x}) :
    perRow B (holes F S B) (F j) ≤ 26 * (holes F S B).card := by
  exact one hB (v j) hole_subset (by rw [h,card_singleton])
    (fun P hp => by rw [h]; exact hole_disj hx hp)

theorem other_cost {F : Family} {S : Rows} {i j : Index} (v : valid F)
    (hi : i ∈ S) (m : mult F S (F i) = 1) (hj : j ∈ S.erase i) :
    perRow (F i) (holes F S (F i)) (F j) ≤
      Parity.other (holes F S (F i)).card
        (max (2 * (zeros F S (F i)).card - 4) ((zeros F S (F i)).card - 1)) := by
  obtain ⟨ne,h⟩ := mem_erase.mp hj
  have posR : 0 < (F i \ F j).card := by
    by_contra! he
    have ss := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero he))
    have eq : F i = F j := eq_of_subset_of_card_le ss (by rw [v i, v j])
    obtain ⟨x,hx⟩ := card_eq_one.mp m
    have a : i ∈ S.filter (fun t => F t = F i) := mem_filter.mpr ⟨hi,rfl⟩
    have b : j ∈ S.filter (fun t => F t = F i) := mem_filter.mpr ⟨h,eq.symm⟩
    rw [hx] at a b
    exact ne ((mem_singleton.mp b).trans (mem_singleton.mp a).symm)
  unfold Parity.other
  have cases : (F i \ F j).card = 1 ∨ (F i \ F j).card = 2 ∨
      (F i \ F j).card = 3 ∨ 4 ≤ (F i \ F j).card := by omega
  rcases cases with u|u|u|u
  · obtain ⟨x,hx⟩ := card_eq_one.mp u
    have p : x ∈ pos F S (F i) := by
      have sb : ({x} : Block) ⊆ F i := hx ▸ sdiff_subset
      exact mem_filter.mpr ⟨sb (mem_singleton_self _), card_pos.mpr ⟨j,mem_filter.mpr ⟨h,hx⟩⟩⟩
    exact le_max_of_le_left (one_cost v (v i) p hx)
  · apply le_max_of_le_right
    apply le_max_of_le_left
    apply (two (v i) (v j) hole_subset u (no_hole h)).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 50 (touch_le sdiff_subset u)) _
  · exact le_max_of_le_right (le_max_of_le_right (three (v i) (v j) hole_subset u))
  · exact le_max_of_le_left (four_plus (v i) (v j) hole_subset u)

theorem dist_erase {F : Family} {S : Rows} {i j : Index} {R : Block}
    (hr : 0 < R.card) (hj : j ∈ distRows F S (F i) R) : j ∈ S.erase i := by
  obtain ⟨a,b⟩ := mem_filter.mp hj
  refine mem_erase.mpr ⟨?_,a⟩
  intro e
  subst j
  rw [← b] at hr
  simp at hr

theorem positive_group {F : Family} {S : Rows} (i : Index) (v : valid F) :
    ∃ A : Rows, A ⊆ S.erase i ∧
      (∀ j ∈ A, (F i \ F j).card = 1) ∧
      A.card = (pos F S (F i)).card + (many F S (F i)).card ∧
      (∑ j ∈ A, perRow (F i) (holes F S (F i)) (F j)) ≤
        26 * (holes F S (F i)).card * ((pos F S (F i)).card + (many F S (F i)).card) := by
  let q := fun x => 1 + if x ∈ many F S (F i) then 1 else 0
  let d := fun x : Point => distRows F S (F i) {x}
  let p := pos F S (F i)
  have qq : (∑ x ∈ p, q x) = (pos F S (F i)).card + (many F S (F i)).card := by
    have eq : (p.filter fun x => x ∈ many F S (F i)) = many F S (F i) := by
      ext x
      simp only [p, pos, many, mem_filter]
      constructor
      · exact fun e => e.2
      · rintro ⟨h,g⟩; exact ⟨⟨h,by omega⟩,h,g⟩
    unfold q
    rw [sum_add_distrib, sum_count, eq]
    simp [p]
  have enough : ∀ x ∈ p, q x ≤ (d x).card := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    change q x ≤ deg F S (F i) x
    unfold q
    split
    · rename_i e
      exact (mem_filter.mp e).2
    · exact hx'
  have unique : ∀ x ∈ p, ∀ y ∈ p, ∀ j ∈ d x, j ∈ d y → x = y := by
    intro x _ y _ j a b
    have eq : ({x} : Block) = {y} := (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
    simpa using eq
  have pay : ∀ x ∈ p, ∀ j ∈ d x,
      perRow (F i) (holes F S (F i)) (F j) ≤ 26 * (holes F S (F i)).card :=
    fun _ hx _ hj => one_cost v (v i) hx (mem_filter.mp hj).2
  obtain ⟨A,ha,ca,sa⟩ := chooseRows p d q
    (fun _ => 26 * (holes F S (F i)).card)
    (fun j => perRow (F i) (holes F S (F i)) (F j)) enough unique pay
  refine ⟨A, ?_, ?_, ca.trans qq, ?_⟩
  · intro j hj
    obtain ⟨x,_,hx⟩ := ha j hj
    exact dist_erase (R := {x}) (by simp) hx
  · intro j hj
    obtain ⟨x,_,hx⟩ := ha j hj
    rw [(mem_filter.mp hx).2, card_singleton]
  · rw [← sum_mul, qq, Nat.mul_comm] at sa
    exact sa

theorem edge_group {F : Family} {S : Rows} (i : Index) (v : valid F) :
    ∃ A : Rows, A ⊆ S.erase i ∧
      (∀ j ∈ A, (F i \ F j).card = 2) ∧
      A.card = (edges F S (F i)).card ∧
      (∑ j ∈ A, perRow (F i) (holes F S (F i)) (F j)) ≤
        50 * (∑ R ∈ edges F S (F i), touch (holes F S (F i)) R) +
        (edges F S (F i)).card * (holes F S (F i)).card := by
  let e := edges F S (F i)
  let d := distRows F S (F i)
  let H := holes F S (F i)
  have enough : ∀ R ∈ e, 1 ≤ (d R).card := fun _ h => (mem_filter.mp h).2
  have unique : ∀ R ∈ e, ∀ T ∈ e, ∀ j ∈ d R, j ∈ d T → R = T :=
    fun _ _ _ _ _ a b => (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
  have pay : ∀ R ∈ e, ∀ j ∈ d R, perRow (F i) H (F j) ≤ 50 * touch H R + H.card := by
    intro R h j hj
    obtain ⟨u,t⟩ := mem_filter.mp hj
    have c : (F i \ F j).card = 2 := by rw [t, edge_card h]
    have b := two (v i) (v j) (hole_subset (F := F) (S := S)) c (no_hole u)
    rw [t] at b
    exact b
  obtain ⟨A,ha,ca,sa⟩ := chooseRows e d (fun _ => 1)
    (fun R => 50 * touch H R + H.card)
    (fun j => perRow (F i) H (F j)) enough unique pay
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨R,h,hx⟩ := ha j hj
    exact dist_erase (R := R) (by rw [edge_card h]; decide) hx
  · intro j hj
    obtain ⟨R,h,hx⟩ := ha j hj
    rw [(mem_filter.mp hx).2, edge_card h]
  · simpa [e] using ca
  · simp only [one_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      Nat.cast_id] at sa
    exact sa

end P001.Inc

/- Sum the charged rows and the remaining rows. The graph estimate hJ is the
   only input about the number of adjacent edge/nonedge pairs. -/
namespace P001
open Inc

theorem incidence {F : Family} {S : Rows} {i : Index} (v : valid F) (hi : i ∈ S)
    (m : mult F S (F i) = 1) (s : ℕ) (hs : S.card ≤ s)
    (hJ : (∑ R ∈ edges F S (F i),
      ((holes F S (F i)).filter fun P => (P ∩ R).card = 1).card) ≤
        2 * (2*(edges F S (F i)).card*(holes F S (F i)).card / (zeros F S (F i)).card)) :
    let a := (pos F S (F i)).card
    let w := (many F S (F i)).card
    let n := (zeros F S (F i)).card
    let r := (edges F S (F i)).card
    let k := (holes F S (F i)).card
    let j := 2 * (2*r*k/n)
    a+w+r < s ∧ (∑ P ∈ holes F S (F i), overlap F S i P) ≤
      26*k*(a+w)+50*j+r*k+(s-1-(a+w)-r)*Parity.other k (max (2*n-4) (n-1)) := by
  intro a w n r k j
  let g := a + w
  let U := S.erase i
  let f := fun t => perRow (F i) (holes F S (F i)) (F t)
  let M := Parity.other k (max (2*n-4) (n-1))
  obtain ⟨A,ha,da,ca,sa⟩ := positive_group (S := S) i v
  obtain ⟨E,he,de,ce,se⟩ := edge_group (S := S) i v
  change A.card = g at ca
  change E.card = r at ce
  have dis : Disjoint A E := by
    apply disjoint_left.mpr
    intro t ta te
    have := da t ta
    have := de t te
    omega
  have sub : A ∪ E ⊆ U := union_subset ha he
  have cap : U.card = S.card - 1 := card_erase_of_mem hi
  have selected : (A ∪ E).card = g + r := by rw [card_union_of_disjoint dis,ca,ce]
  have size := card_le_card sub
  have nonempty := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have use : g+r < s := by omega
  refine ⟨use, ?_⟩
  have rest : (∑ t ∈ U \ (A ∪ E), f t) ≤ (s-1-g-r)*M := by
    have rm : (U \ (A ∪ E)).card ≤ s-1-g-r := by
      rw [card_sdiff_of_subset sub, selected, cap]; omega
    refine le_trans ?_ (Nat.mul_le_mul_right M rm)
    have h : ∀ t ∈ U \ (A ∪ E), f t ≤ M :=
      fun _ h => other_cost v hi m (mem_sdiff.mp h).1
    simpa using sum_le_card_nsmul _ f M h
  have edge_pay : (∑ t ∈ E, f t) ≤ 50*j+r*k :=
    se.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 50 hJ) _)
  have all : (∑ t ∈ (A ∪ E), f t) ≤ 26*k*g+50*j+r*k := by
    rw [sum_union dis, add_assoc (26*k*g)]
    exact Nat.add_le_add sa edge_pay
  rw [rearrange]
  change (∑ t ∈ U, f t) ≤ 26*k*g+50*j+r*k+(s-1-g-r)*M
  rw [← sum_sdiff sub, add_comm]
  exact Nat.add_le_add all rest

end P001
