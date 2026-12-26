import LowBasics
open Finset
namespace P001.Low

/-- Points of V in a remaining row meeting the core in three points. -/
def marked (F : Family) (S : Rows) (A V : Block) : Block :=
  V ∩ (((S \ cover F S A).filter fun j => hits (F j) A = 3).biUnion F)

/-- A remaining row meeting the core in two points can use only these pairs. -/
def extra (F : Family) (S : Rows) (A : Block) : Finset Block :=
  ((S \ cover F S A).filter fun j => hits (F j) A = 2).biUnion fun j =>
    powersetCard 2 (F j \ A)

variable {F : Family} {S : Rows} {A B P Q V : Block}

lemma extra_card (v : valid F) (hc : (cover F S A).card = 2) :
    (extra F S A).card ≤ 6 * (S.card - 2) := by
  have ns : (S \ cover F S A).card = S.card - 2 := by
    rw [card_sdiff_of_subset (show cover F S A ⊆ S from filter_subset _ _),hc]
  unfold extra
  apply (card_biUnion_le_card_mul _ _ 6 ?_).trans
  · rw [Nat.mul_comm _ 6, ← ns]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  · intro j hj
    have h := (mem_filter.mp hj).2
    have hd := card_sdiff_add_card_inter (F j) A
    rw [inter_comm, v j] at hd
    unfold hits at h
    change (powersetCard 2 (F j \ A)).card ≤ 6
    rw [card_powersetCard, show (F j \ A).card = 4 by omega]
    decide

lemma marked_witness {x : Point} (hx : x ∈ marked F S A V) :
    ∃ j, j ∈ S ∧ j ∉ cover F S A ∧ hits (F j) A = 3 ∧ x ∈ F j := by
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (mem_inter.mp hx).2
  obtain ⟨hjr,h3⟩ := mem_filter.mp hj
  exact ⟨j,(mem_sdiff.mp hjr).1,(mem_sdiff.mp hjr).2,h3,hxj⟩

lemma four_of_mark {x : Point} {j : Index} (hd : Disjoint A Q)
    (hz : ¬ 0 < (high F S (A ∪ Q)).card) (js : j ∈ S)
    (h3 : hits (F j) A = 3) (hx : x ∈ Q) (hxj : x ∈ F j) :
    j ∈ four F S (A ∪ Q) := by
  refine mem_filter.mpr ⟨js, le_antisymm (no_high hz js) ?_⟩
  rw [hit_union _ hd,h3]
  have h : 0 < hits (F j) Q := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxj⟩⟩
  omega

lemma marked_loss (a4 : A.card = 4) (av : Disjoint A V) (hc : (cover F S A).card = 2)
    (hq : Q ∈ powersetCard 2 (marked F S A V)) :
    4 ≤ lo4 F S (A ∪ Q) := by
  apply loss_ge_four
  intro hz
  obtain ⟨qw,q2⟩ := mem_powersetCard.mp hq
  have d : Disjoint A Q := av.mono_right (qw.trans inter_subset_left)
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp q2
  have xm : x ∈ ({x,y} : Block) := by simp
  have ym : y ∈ ({x,y} : Block) := by simp
  obtain ⟨i,is',in',i3,xi⟩ := marked_witness (qw xm)
  obtain ⟨j,js,jn,j3,yj⟩ := marked_witness (qw ym)
  have ij : i ≠ j := by
    rintro rfl
    have h := no_high hz is'
    have sub : ({x,y} : Block) ⊆ F i := by
      intro z hz'
      simp only [mem_insert, mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact xi
      · exact yj
    rw [hit_union _ d, i3, (hit_full _ _).mpr sub, q2] at h
    omega
  have fm := four_of_mark d hz is' i3 xm xi
  have gm := four_of_mark d hz js j3 ym yj
  have sub : insert i (insert j (cover F S A)) ⊆ four F S (A ∪ {x,y}) :=
    insert_subset_iff.mpr ⟨fm,insert_subset_iff.mpr ⟨gm,cover_four a4 hz⟩⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem (by simp [ij,in']),card_insert_of_notMem jn,hc] at h
  exact h

lemma unmarked_loss (a4 : A.card = 4) (av : Disjoint A V) (hc : (cover F S A).card = 2)
    (hq : Q ∈ powersetCard 2 (V \ marked F S A V) \ extra F S A) :
    13 ≤ lo4 F S (A ∪ Q) := by
  apply loss_ge_thirteen
  intro _
  obtain ⟨qg,ne⟩ := mem_sdiff.mp hq
  obtain ⟨qx,q2⟩ := mem_powersetCard.mp qg
  have qv := qx.trans sdiff_subset
  have d : Disjoint A Q := av.mono_right qv
  suffices sub : four F S (A ∪ Q) ⊆ cover F S A by
    exact (card_le_card sub).trans hc.le
  intro j hj
  obtain ⟨js,h4⟩ := mem_filter.mp hj
  by_contra jn
  have jrest : j ∈ S \ cover F S A := mem_sdiff.mpr ⟨js,jn⟩
  have hf : hits (F j) A ≠ A.card := fun e => jn (mem_filter.mpr ⟨js,(hit_full _ _).mp e⟩)
  have h1 := hit_le (F j) A
  have h2 := hit_le (F j) Q
  rw [hit_union _ d] at h4
  by_cases h3 : hits (F j) A = 3
  · have h : 0 < hits (F j) Q := by omega
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨xq,xj⟩ := mem_inter.mp hx
    apply (mem_sdiff.mp (qx xq)).2
    exact mem_inter.mpr ⟨qv xq,mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jrest,h3⟩,xj⟩⟩
  · have ha : hits (F j) A = 2 := by omega
    have qj : Q ⊆ F j := (hit_full _ _).mp (by omega)
    have qd : Q ⊆ F j \ A := fun _ hx =>
      mem_sdiff.mpr ⟨qj hx,disjoint_left.mp d.symm hx⟩
    apply ne
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jrest,ha⟩,mem_powersetCard.mpr ⟨qd,q2⟩⟩

/-- Mixed pairs do not need any charge. The two monochromatic classes are disjoint. -/
lemma free_loss (v : valid F) (a4 : A.card = 4) (av : Disjoint A V)
    (hc : (cover F S A).card = 2) :
    let x := (V \ marked F S A V).card
    13 * (x.choose 2 - 6 * (S.card - 2)) + 4 * ((V.card-x).choose 2) ≤
      ∑ Q ∈ powersetCard 2 V, lo4 F S (A ∪ Q) := by
  let W := marked F S A V
  let X := V \ W
  let G := powersetCard 2 X \ extra F S A
  let H := powersetCard 2 W
  let f := fun Q => lo4 F S (A ∪ Q)
  have wv : W ⊆ V := inter_subset_left
  have gw : Disjoint G H := by
    apply disjoint_left.mpr
    intro Q hg hh
    obtain ⟨qx,q2⟩ := mem_powersetCard.mp (mem_sdiff.mp hg).1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact (mem_sdiff.mp (qx hx)).2 ((mem_powersetCard.mp hh).1 hx)
  have small : G ∪ H ⊆ powersetCard 2 V :=
    union_subset (sdiff_subset.trans (powersetCard_mono sdiff_subset)) (powersetCard_mono wv)
  have gg : 13 * G.card ≤ ∑ Q ∈ G, f Q :=
    sum_lower (fun _ h => unmarked_loss a4 av hc h)
  have hh : 4 * H.card ≤ ∑ Q ∈ H, f Q :=
    sum_lower (fun _ h => marked_loss a4 av hc h)
  have countG : X.card.choose 2 - 6 * (S.card - 2) ≤ G.card := by
    have e := extra_card v hc
    have t := card_sdiff_add_card_inter (powersetCard 2 X) (extra F S A)
    have u : ((powersetCard 2 X) ∩ extra F S A).card ≤ (extra F S A).card :=
      card_le_card inter_subset_right
    rw [card_powersetCard] at t
    unfold G
    omega
  have countH : H.card = (V.card - X.card).choose 2 := by
    have ww := card_le_card wv
    unfold H X
    rw [card_powersetCard,card_sdiff_of_subset wv,show V.card - (V.card - W.card) = W.card by omega]
  change 13 * (X.card.choose 2 - 6 * (S.card - 2)) + 4 * ((V.card - X.card).choose 2) ≤ _
  calc
    _ ≤ 13 * G.card + 4 * H.card := by rw [countH]; omega
    _ ≤ (∑ Q ∈ G, f Q) + ∑ Q ∈ H, f Q := Nat.add_le_add gg hh
    _ = ∑ Q ∈ G ∪ H, f Q := (sum_union gw).symm
    _ ≤ _ := sum_le_sum_of_subset small

end P001.Low
