import Core
open Finset
namespace P001.Low

/-- Rows containing a fixed core and their outside points. -/
def cover (F : Family) (S : Rows) (A : Block) : Rows :=
  S.filter fun j => A ⊆ F j
def used (F : Family) (S : Rows) (B A : Block) : Block :=
  (cover F S A).biUnion fun j => F j \ B
def free (F : Family) (S : Rows) (B A : Block) : Block :=
  outside B \ used F S B A

variable {F : Family} {S : Rows} {A B P Q V : Block}

lemma core_card (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B) : (B \ P).card = 4 := by
  obtain ⟨ps, pc⟩ := mem_powersetCard.mp pp
  rw [card_sdiff_of_subset ps, b6, pc]

lemma outside_card (b6 : B.card = 6) : (outside B).card = 27 := by
  unfold outside
  rw [card_sdiff_of_subset (subset_univ B), card_fin, b6]

lemma used_subset : used F S B A ⊆ outside B := by
  intro x hx
  obtain ⟨j, _, h⟩ := mem_biUnion.mp hx
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩

lemma free_card (b6 : B.card = 6) :
    (free F S B A).card = 27 - (used F S B A).card := by
  unfold free
  rw [card_sdiff_of_subset used_subset, outside_card b6]

lemma used_zero (v : valid F) (b6 : B.card = 6) (ab : A ⊆ B) :
    (used F S B A).card = 0 ↔ (cover F S A).card = mult F S B := by
  have sub : (S.filter fun j => F j = B) ⊆ cover F S A := by
    intro j hj
    obtain ⟨js, eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨js, eq.symm ▸ ab⟩
  constructor
  · intro hz
    suffices eq : (S.filter fun j => F j = B) = cover F S A by
      unfold mult
      rw [eq]
    apply Subset.antisymm sub
    intro j hj
    have jb : F j ⊆ B := by
      intro x hx
      by_contra h
      have hm : x ∈ used F S B A :=
        mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hx,h⟩⟩
      rw [card_eq_zero.mp hz] at hm
      exact notMem_empty _ hm
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, eq_of_subset_of_card_le jb (by rw [b6,v j])⟩
  · intro h
    have eq := eq_of_subset_of_card_le sub h.le
    by_contra ne
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hx
    rw [← eq] at hj
    obtain ⟨jx,nb⟩ := mem_sdiff.mp hx'
    rw [(mem_filter.mp hj).2] at jx
    exact nb jx

lemma disj (ab : A ⊆ B) (qo : Q ⊆ outside B) : Disjoint A Q := by
  exact disjoint_left.mpr fun _ ha hq => (mem_sdiff.mp (qo hq)).2 (ab ha)

lemma hit_union (T : Block) (d : Disjoint A Q) :
    hits T (A ∪ Q) = hits T A + hits T Q := by
  unfold hits
  rw [union_inter_distrib_right, card_union_of_disjoint
    ((d.mono_left inter_subset_left).mono_right inter_subset_left)]

lemma hit_le (T V : Block) : hits T V ≤ V.card := card_le_card inter_subset_left

lemma hit_full (T V : Block) : hits T V = V.card ↔ V ⊆ T := by
  unfold hits
  constructor
  · intro h
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h.ge)
  · intro h
    rw [inter_eq_left.mpr h]

lemma no_high {d : Block} (hz : ¬ 0 < (high F S d).card) {j : Index} (js : j ∈ S) :
    hits (F j) d ≤ 4 := by
  by_contra h
  apply hz
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨js, by omega⟩⟩

lemma cover_four (a4 : A.card = 4) (hz : ¬ 0 < (high F S (A ∪ Q)).card) :
    cover F S A ⊆ four F S (A ∪ Q) := by
  intro j hj
  obtain ⟨js,aj⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨js,le_antisymm (no_high hz js) ?_⟩
  rw [← a4]
  exact card_le_card (subset_inter subset_union_left aj)

lemma loss_ge_four {d : Block}
    (h : ¬ 0 < (high F S d).card → 4 ≤ (four F S d).card) : 4 ≤ lo4 F S d := by
  unfold lo4 fourLoss
  by_cases hz : 0 < (high F S d).card
  · rw [ite_eq_left hz]; decide
  · specialize h hz
    rw [ite_eq_right hz, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma loss_ge_thirteen {d : Block}
    (h : ¬ 0 < (high F S d).card → (four F S d).card ≤ 2) : 13 ≤ lo4 F S d := by
  unfold lo4 fourLoss
  by_cases hz : 0 < (high F S d).card
  · rw [ite_eq_left hz]; decide
  · rw [ite_eq_right hz, ite_eq_left (h hz)]

lemma sum_lower {T : Finset Block} {f : Block → ℕ} {n : ℕ}
    (h : ∀ q ∈ T, n ≤ f q) : n * T.card ≤ ∑ q ∈ T, f q := by
  calc
    n * T.card = ∑ _ ∈ T, n := by rw [sum_const_nat (m := n) (by intros; rfl), Nat.mul_comm]
    _ ≤ _ := sum_le_sum h

lemma touch (a4 : A.card = 4) (ab : A ⊆ B)
    (hq : Q ∈ extPairs B \ powersetCard 2 (free F S B A)) :
    lo4 F S (A ∪ Q) = 16 := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp hq
  obtain ⟨qo,q2⟩ := mem_powersetCard.mp he
  have ns : ¬ Q ⊆ free F S B A := fun h => hn (mem_powersetCard.mpr ⟨h,q2⟩)
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp ns
  have xu : x ∈ used F S B A := by
    by_contra n
    exact nx (mem_sdiff.mpr ⟨qo hx,n⟩)
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp xu
  obtain ⟨js,aj⟩ := mem_filter.mp hj
  have highj : 5 ≤ hits (F j) (A ∪ Q) := by
    rw [hit_union _ (disj ab qo), (hit_full _ _).mpr aj, a4]
    have h : 0 < hits (F j) Q :=
      card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,(mem_sdiff.mp hxj).1⟩⟩
    omega
  have hz : 0 < (high F S (A ∪ Q)).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨js,highj⟩⟩
  unfold lo4 fourLoss
  rw [ite_eq_left hz]

lemma pair_split (b6 : B.card = 6) (pp : P ∈ powersetCard 2 B) :
    pairLoss F S B P =
      16 * (351 - (free F S B (B \ P)).card.choose 2) +
      ∑ Q ∈ powersetCard 2 (free F S B (B \ P)), lo4 F S ((B \ P) ∪ Q) := by
  have sub : powersetCard 2 (free F S B (B \ P)) ⊆ extPairs B := powersetCard_mono sdiff_subset
  have ec : (extPairs B).card = 351 := by
    unfold extPairs
    rw [card_powersetCard,outside_card b6]
    decide
  unfold pairLoss
  rw [← sum_sdiff sub, sum_const_nat (m := 16) (fun _ h => touch (core_card b6 pp) sdiff_subset h),
    card_sdiff_of_subset sub, ec, card_powersetCard, Nat.mul_comm _ 16]

end P001.Low
