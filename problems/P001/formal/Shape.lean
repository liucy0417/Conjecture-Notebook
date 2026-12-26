import Attain
import High
import Budget
open Finset
namespace P001

/-- A block with six neighbours all using the same new point gives all seven
    six-subsets of the augmented block. -/
theorem swaps_structure {F : Family} {S : Rows} {B : Block}
    (b6 : B.card = 6) (mb : mult F S B = 1)
    (swaps : ∃ y ∈ outside B, ∀ x ∈ B, insert y (B.erase x) ∈ S.image F) :
    ∃ U : Block, U.card = 7 ∧ ∀ x ∈ U, U.erase x ∈ S.image F := by
  obtain ⟨y,hy,cover⟩ := swaps
  have hn : y ∉ B := (mem_sdiff.mp hy).2
  refine ⟨insert y B, by rw [card_insert_of_notMem hn,b6],?_⟩
  intro x hx
  rcases mem_insert.mp hx with e | hx
  · subst x
    rw [erase_insert hn]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < mult F S B by omega)
    exact mem_image.mpr ⟨i,mem_filter.mp hi⟩
  · have ne : y ≠ x := fun h => hn (h.symm ▸ hx)
    rw [erase_insert_of_ne ne]
    exact cover x hx

/-- Seven distinct deletion sets exhaust the seven light rows. Each occurs
    exactly once even when multiplicities are taken in all sixteen rows. -/
private theorem light_structure {F : Family} {U : Block}
    (h7 : (light F).card = 7) (u7 : U.card = 7)
    (hu : ∀ x ∈ U, U.erase x ∈ (light F).image F) :
    (∀ i ∈ light F, F i ⊆ U) ∧ (∀ x ∈ U, mult F univ (U.erase x) = 1) := by
  have he : U.image U.erase = (light F).image F := by
    have hs : U.image U.erase ⊆ (light F).image F := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact hu x hx
    apply eq_of_subset_of_card_le hs
    rw [card_image_of_injOn (erase_injOn U),u7,← h7]
    exact card_image_le
  have inj : Set.InjOn F ↑(light F) := by
    apply card_image_iff.mp
    rw [← he,card_image_of_injOn (erase_injOn U),u7,h7]
  constructor
  · intro i hi
    have hi' : F i ∈ U.image U.erase := he.symm ▸ mem_image_of_mem F hi
    obtain ⟨x,_,hx⟩ := mem_image.mp hi'
    rw [← hx]
    exact erase_subset _ _
  · intro x hx
    obtain ⟨i,hi,hi'⟩ := mem_image.mp (hu x hx)
    unfold mult
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    constructor
    · intro hj
      have ej : F j = F i := (mem_filter.mp hj).2.trans hi'.symm
      have hj' : j ∈ light F :=
        mem_filter.mpr ⟨mem_univ _,ej.symm ▸ (mem_filter.mp hi).2⟩
      exact mem_singleton.mpr (inj hj' hi ej)
    · intro hji
      rw [mem_singleton.mp hji]
      exact mem_filter.mpr ⟨mem_univ _,hi'⟩

/-- Describing a maximizer by exact multiplicities needs no arbitrary ordering
    of the underlying points, blocks or row indices. -/
theorem shape_of_light {F : Family} (v : valid F)
    (win : 451392 ≤ outcomes F)
    (ht : (types F).card = 3) (h7 : (light F).card = 7)
    (hu : ∃ U : Block, U.card = 7 ∧ ∀ x ∈ U, U.erase x ∈ (light F).image F) :
    ∃ U X Y Z : Block, U.card = 7 ∧ X.card = 6 ∧ Y.card = 6 ∧ Z.card = 6 ∧
      separated U X Y Z ∧ (∀ x ∈ U, mult F univ (U.erase x) = 1) ∧
      mult F univ X = 3 ∧ mult F univ Y = 3 ∧ mult F univ Z = 3 := by
  obtain ⟨U,u7,hu⟩ := hu
  obtain ⟨hsub,honce⟩ := light_structure h7 u7 hu
  obtain ⟨X,Y,Z,xy,xz,yz,htypes⟩ := card_eq_three.mp ht
  have heavy (T : Block) (hT : T ∈ types F) : T.card = 6 ∧ 3 ≤ mult F univ T := by
    obtain ⟨ht',hm⟩ := mem_filter.mp hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    exact ⟨v i,hm⟩
  obtain ⟨x6,mx⟩ := heavy X (by rw [htypes];simp)
  obtain ⟨y6,my⟩ := heavy Y (by rw [htypes];simp)
  obtain ⟨z6,mz⟩ := heavy Z (by rw [htypes];simp)
  have supp : ∀ i, F i ⊆ U ∨ F i = X ∨ F i = Y ∨ F i = Z := by
    intro i
    by_cases h : F i ∈ types F
    · right
      rw [htypes] at h
      simpa only [mem_insert,mem_singleton] using h
    · exact Or.inl (hsub i (mem_filter.mpr ⟨mem_univ _,h⟩))
  have mass : ∑ T ∈ types F, mult F univ T = 9 := by
    unfold mult
    rw [sum_card_fiberwise_eq_card_filter]
    have h := card_filter_add_card_filter_not (s := univ) (fun i => F i ∈ types F)
    rw [card_fin] at h
    unfold light at h7
    omega
  rw [htypes,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton] at mass
  exact ⟨U,X,Y,Z,u7,x6,y6,z6,necessary_separation u7 x6 y6 z6 supp win,
    honce,by omega,by omega,by omega⟩

/-- Once the local extremal argument gives the light rows, this equivalence
    classifies the original indexed families, including all allowed overlaps. -/
theorem classification_from
    (rigid : ∀ F : Family, valid F → 451392 ≤ outcomes F →
      (types F).card = 3 ∧ (light F).card = 7 ∧
      ∃ U : Block, U.card = 7 ∧ ∀ x ∈ U, U.erase x ∈ (light F).image F) :
    ∀ F : Family, valid F → (451392 ≤ outcomes F ↔
      ∃ U X Y Z : Block, U.card = 7 ∧ X.card = 6 ∧ Y.card = 6 ∧ Z.card = 6 ∧
        separated U X Y Z ∧ (∀ x ∈ U, mult F univ (U.erase x) = 1) ∧
        mult F univ X = 3 ∧ mult F univ Y = 3 ∧ mult F univ Z = 3) := by
  intro F v
  constructor
  · intro win
    obtain ⟨ht,h7,hu⟩ := rigid F v win
    exact shape_of_light v win ht h7 hu
  · rintro ⟨U,X,Y,Z,u7,x6,y6,z6,sep,once,mx,my,mz⟩
    refine attain_by_parts u7 x6 y6 z6 ?_ mx.ge my.ge mz.ge sep
    intro x hx
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < mult F univ (U.erase x) by rw [once x hx];decide)
    exact mem_image.mpr ⟨i,mem_filter.mp hi⟩

end P001
