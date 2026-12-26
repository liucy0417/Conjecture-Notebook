import Counting
open Finset
namespace P001

/-- Four underlying sets share at most one point in each pair. -/
def separated (U X Y Z : Block) : Prop :=
  (U ∩ X).card ≤ 1 ∧ (U ∩ Y).card ≤ 1 ∧ (U ∩ Z).card ≤ 1 ∧
  (X ∩ Y).card ≤ 1 ∧ (X ∩ Z).card ≤ 1 ∧ (Y ∩ Z).card ≤ 1

private def event (B : Block) := draws.filter fun d => 4 ≤ hits B d

private theorem event_disjoint {A B : Block} (ha : 4 ≤ A.card) (hb : 4 ≤ B.card) :
    Disjoint (event A) (event B) ↔ (A ∩ B).card ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,_,hp,p2⟩ := exists_subsuperset_card_eq (empty_subset (A ∩ B))
      (n := 2) (by simp) (by omega)
    obtain ⟨u,hpu,hua,u4⟩ := exists_subsuperset_card_eq (hp.trans inter_subset_left)
      (by omega) ha
    obtain ⟨v,hpv,hvb,v4⟩ := exists_subsuperset_card_eq (hp.trans inter_subset_right)
      (by omega) hb
    have hp2 := card_le_card (subset_inter hpu hpv)
    have huv := card_union_add_card_inter u v
    obtain ⟨d,hd,_,d6⟩ := exists_subsuperset_card_eq (subset_univ (u ∪ v))
      (n := 6) (by omega) (by rw [card_fin]; decide)
    have hdu : 4 ≤ hits A d := by
      rw [← u4]; exact card_le_card (subset_inter (subset_union_left.trans hd) hua)
    have hdv : 4 ≤ hits B d := by
      rw [← v4]; exact card_le_card (subset_inter (subset_union_right.trans hd) hvb)
    exact disjoint_left.mp h (mem_filter.mpr ⟨mem_draws.mpr d6,hdu⟩)
      (mem_filter.mpr ⟨mem_draws.mpr d6,hdv⟩)
  · intro h
    apply disjoint_left.mpr
    intro d hA hB
    obtain ⟨hd,hA'⟩ := mem_filter.mp hA
    obtain ⟨_,hB'⟩ := mem_filter.mp hB
    have hd6 := mem_draws.mp hd
    have hi := card_le_card (show (d ∩ A) ∩ (d ∩ B) ⊆ A ∩ B from
      inter_subset_inter inter_subset_right inter_subset_right)
    have hu := card_le_card (show (d ∩ A) ∪ (d ∩ B) ⊆ d from
      union_subset inter_subset_left inter_subset_left)
    have he := card_union_add_card_inter (d ∩ A) (d ∩ B)
    unfold hits at hA' hB'
    omega

private theorem all_labels_of_high {F : Family} {d : Block} {i : Index}
    (h : 5 ≤ hits (F i) d) : score F univ d = 16 := by
  have hi : i ∈ high F univ d := mem_filter.mpr ⟨mem_univ _,h⟩
  exact ite_eq_left (Or.inl (show 1 ≤ (high F univ d).card from card_pos.mpr ⟨i,hi⟩))

private theorem all_labels_of_four {F : Family} {d : Block}
    (h : 3 ≤ (four F univ d).card) : score F univ d = 16 :=
  ite_eq_left (Or.inr h)

private theorem triple_full {F : Family} {B d : Block} (hm : 3 ≤ mult F univ B)
    (hd : d ∈ event B) : score F univ d = 16 := by
  have hh := (mem_filter.mp hd).2
  by_cases h : hits B d = 4
  · apply all_labels_of_four
    refine hm.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; exact h⟩
  · have hpos : 0 < mult F univ B := by omega
    obtain ⟨i,hi⟩ := card_pos.mp hpos
    apply all_labels_of_high (i := i)
    rw [(mem_filter.mp hi).2]
    omega

private theorem seven_full {F : Family} {U d : Block} (u7 : U.card = 7)
    (cover : ∀ x ∈ U, U.erase x ∈ (univ : Rows).image F) (hd : d ∈ event U) :
    score F univ d = 16 := by
  obtain ⟨h,hh⟩ := mem_filter.mp hd
  have d6 := mem_draws.mp h
  have hc : (U \ d).card + hits U d = 7 := by
    rw [hits,inter_comm,card_sdiff_add_card_inter,u7]
  have he : ∀ x ∈ U \ d, hits (U.erase x) d = hits U d := by
    intro x hx
    rw [hits, inter_erase, erase_eq_of_notMem (notMem_mono inter_subset_left (mem_sdiff.mp hx).2)]
    rfl
  by_cases h4 : hits U d = 4
  · apply all_labels_of_four
    have hi : (U \ d).image U.erase ⊆ (four F univ d).image F := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,heq⟩ := mem_image.mp (cover x (mem_sdiff.mp hx).1)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [heq,he x hx,h4]⟩,heq⟩
    have hle := (card_le_card hi).trans card_image_le
    rw [card_image_of_injOn (show Set.InjOn U.erase ↑(U \ d) from
      fun _ hx _ _ e => (erase_inj U (mem_sdiff.mp hx).1).mp e)] at hle
    omega
  · have hle := hits_le_draw U d
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U \ d).card by omega)
    obtain ⟨i,_,hi⟩ := mem_image.mp (cover x (mem_sdiff.mp hx).1)
    apply all_labels_of_high (i := i)
    rw [hi,he x hx]
    omega

private def events (U X Y Z : Block) := event U ∪ (event X ∪ (event Y ∪ event Z))

private theorem events_sub (U X Y Z : Block) : events U X Y Z ⊆ draws :=
  union_subset (filter_subset _ _) (union_subset (filter_subset _ _)
    (union_subset (filter_subset _ _) (filter_subset _ _)))

private theorem events_count {U X Y Z : Block} (u7 : U.card = 7)
    (x6 : X.card = 6) (y6 : Y.card = 6) (z6 : Z.card = 6) :
    28212 ≤ (events U X Y Z).card ↔ separated U X Y Z := by
  have hU : (event U).card = 11928 := by
    rw [event,count_atLeast U (Or.inr u7),ite_eq_right (by omega)]
  have count (V : Block) (h : V.card = 6) : (event V).card = 5428 := by
    rw [event,count_atLeast V (Or.inl h),ite_eq_left h]
  have hX := count X x6
  have hY := count Y y6
  have hZ := count Z z6
  have dUX := event_disjoint (A := U) (B := X) (by omega) (by omega)
  have dUY := event_disjoint (A := U) (B := Y) (by omega) (by omega)
  have dUZ := event_disjoint (A := U) (B := Z) (by omega) (by omega)
  have dXY := event_disjoint (A := X) (B := Y) (by omega) (by omega)
  have dXZ := event_disjoint (A := X) (B := Z) (by omega) (by omega)
  have dYZ := event_disjoint (A := Y) (B := Z) (by omega) (by omega)
  unfold separated events
  rw [← dUX, ← dUY, ← dUZ, ← dXY, ← dXZ, ← dYZ]
  have hu : Disjoint (event U) (event X ∪ (event Y ∪ event Z)) ↔
      Disjoint (event U) (event X) ∧ Disjoint (event U) (event Y) ∧
      Disjoint (event U) (event Z) := by rw [disjoint_union_right,disjoint_union_right]
  have hx := @disjoint_union_right _ _ (event X) (event Y) (event Z)
  constructor
  · intro h
    have hu' := card_union_le (event U) (event X ∪ (event Y ∪ event Z))
    have hx' := card_union_le (event X) (event Y ∪ event Z)
    have hy' := card_union_le (event Y) (event Z)
    obtain ⟨ux,uy,uz⟩ := hu.mp (card_union_eq_card_add_card.mp (by omega))
    obtain ⟨xy,xz⟩ := hx.mp (card_union_eq_card_add_card.mp (by omega))
    exact ⟨ux,uy,uz,xy,xz,card_union_eq_card_add_card.mp (by omega)⟩
  · rintro ⟨ux,uy,uz,xy,xz,yz⟩
    rw [card_union_of_disjoint (hu.mpr ⟨ux,uy,uz⟩),
      card_union_of_disjoint (hx.mpr ⟨xy,xz⟩),card_union_of_disjoint yz,hU,hX,hY,hZ]

/-- The construction is sufficient even when some pairs meet in one point. -/
theorem attain_by_parts {F : Family} {U X Y Z : Block} (u7 : U.card = 7)
    (x6 : X.card = 6) (y6 : Y.card = 6) (z6 : Z.card = 6)
    (cover : ∀ x ∈ U, U.erase x ∈ (univ : Rows).image F)
    (mx : 3 ≤ mult F univ X) (my : 3 ≤ mult F univ Y) (mz : 3 ≤ mult F univ Z)
    (sep : separated U X Y Z) : 451392 ≤ outcomes F := by
  have hfull : ∀ d ∈ events U X Y Z, score F univ d = 16 := by
    intro d hd
    simp only [events, mem_union] at hd
    rcases hd with h | h | h | h
    · exact seven_full u7 cover h
    · exact triple_full mx h
    · exact triple_full my h
    · exact triple_full mz h
  have hsum := sum_le_sum_of_subset (f := score F univ) (events_sub U X Y Z)
  rw [sum_const_nat hfull] at hsum
  have hc := (events_count u7 x6 y6 z6).mpr sep
  rw [outcomes_total,total]
  omega

/-- If all rows are supported on four underlying sets, a full score requires
    the draw classes to be pairwise disjoint. -/
theorem necessary_separation {F : Family} {U X Y Z : Block} (u7 : U.card = 7)
    (x6 : X.card = 6) (y6 : Y.card = 6) (z6 : Z.card = 6)
    (supp : ∀ i, F i ⊆ U ∨ F i = X ∨ F i = Y ∨ F i = Z)
    (win : 451392 ≤ outcomes F) : separated U X Y Z := by
  have hzero : ∀ d ∈ draws, d ∉ events U X Y Z → score F univ d = 0 := by
    intro d hd hno
    have ht : ∀ i, hits (F i) d < 4 := by
      intro i
      apply Nat.lt_of_not_ge
      intro h
      apply hno
      simp only [events, mem_union, event, mem_filter, hd, true_and]
      rcases supp i with hu | hx | hy | hz
      · exact Or.inl (h.trans (card_le_card (inter_subset_inter_left hu)))
      · rw [hx] at h; exact Or.inr (Or.inl h)
      · rw [hy] at h; exact Or.inr (Or.inr (Or.inl h))
      · rw [hz] at h; exact Or.inr (Or.inr (Or.inr h))
    have hh : high F univ d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := (mem_filter.mp hi).2
      have := ht i
      omega
    have hf : four F univ d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := (mem_filter.mp hi).2
      have := ht i
      omega
    simp [score, weight, hh, hf]
  rw [outcomes_total,total,← sum_subset (events_sub U X Y Z) hzero] at win
  have hub : (∑ d ∈ events U X Y Z, score F univ d) ≤ ∑ _d ∈ events U X Y Z, 16 := by
    refine sum_le_sum fun d _ => ?_
    unfold score weight; split <;> omega
  simp only [sum_const] at hub
  apply (events_count u7 x6 y6 z6).mp
  simpa using (show 28212 ≤ (events U X Y Z).card by
    have hh : (∑ d ∈ events U X Y Z, score F univ d) ≤ (events U X Y Z).card * 16 := by
      simpa using hub
    omega)

/- The public v0.2 family. Lean's points and labels are numbered from zero. -/
def exU : Block := {0,1,2,3,4,5,6}
def exX : Block := {7,8,9,10,11,12}
def exY : Block := {13,14,15,16,17,18}
def exZ : Block := {19,20,21,22,23,24}

def v02 : Family := fun i =>
  if h : i.val < 7 then exU.erase ⟨i.val,by omega⟩
  else if i.val < 10 then exX else if i.val < 13 then exY else exZ

set_option maxHeartbeats 3000000 in
theorem v02_valid : valid v02 := by
  unfold valid
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem v02_lower : 451392 ≤ outcomes v02 := by
  apply attain_by_parts (U := exU) (X := exX) (Y := exY) (Z := exZ)
  all_goals try unfold separated
  all_goals decide +kernel

theorem attainable : ∃ F : Family, valid F ∧ 451392 ≤ outcomes F :=
  ⟨v02,v02_valid,v02_lower⟩

end P001
