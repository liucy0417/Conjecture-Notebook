import Core
import Inc
open Finset
namespace P001
theorem two_mem {A : Block} {x y : Point} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : ({x,y} : Block) ∈ powersetCard 2 A :=
  mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hne⟩

theorem pair_partition {B A : Block} (ha : A ⊆ B) (f : Block → ℕ) :
    (∑ P ∈ powersetCard 2 B, f P) =
      (∑ P ∈ powersetCard 2 A, f P) +
      (∑ P ∈ powersetCard 2 (B \ A), f P) +
      ∑ x ∈ A, ∑ y ∈ B \ A, f {x,y} := by
  let U := powersetCard 2 A
  let V := powersetCard 2 (B \ A)
  let both := U ∪ V
  have sub : both ⊆ powersetCard 2 B := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans ha,(mem_powersetCard.mp h).2⟩
    · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans sdiff_subset,(mem_powersetCard.mp h).2⟩
  have dj : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro p hu hv
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by rw [(mem_powersetCard.mp hu).2]; decide)
    exact (mem_sdiff.mp ((mem_powersetCard.mp hv).1 hx)).2 ((mem_powersetCard.mp hu).1 hx)
  rw [← sum_union dj, ← sum_sdiff sub, Nat.add_comm (∑ _p ∈ powersetCard 2 B \ both, f _p)]
  congr 1
  rw [← sum_product']
  symm
  refine sum_bij (fun xy _ => {xy.1,xy.2}) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hy',hyn⟩ := mem_sdiff.mp hy
    have ne : x ≠ y := by intro he; subst y; contradiction
    refine mem_sdiff.mpr ⟨two_mem (ha hx) hy' ne, ?_⟩
    intro h'
    rcases mem_union.mp h' with h|h
    · exact hyn ((mem_powersetCard.mp h).1 (show y ∈ ({x,y} : Block) by simp))
    · exact (mem_sdiff.mp ((mem_powersetCard.mp h).1 (mem_insert_self ..))).2 hx
  · rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ eq
    obtain ⟨hx,hy⟩ := mem_product.mp h₁
    obtain ⟨hu,hv⟩ := mem_product.mp h₂
    have xmem : x ∈ ({u,v} : Block) := eq ▸ (show x ∈ ({x,y}:Block) by simp)
    have ymem : y ∈ ({u,v} : Block) := eq ▸ (show y ∈ ({x,y}:Block) by simp)
    have hy' := (mem_sdiff.mp hy).2
    have hv' := (mem_sdiff.mp hv).2
    simp only [mem_insert, mem_singleton] at xmem ymem
    apply Prod.ext <;> simp only <;> grind
  · intro P h
    obtain ⟨hp,hn⟩ := mem_sdiff.mp h
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp hp
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    have xx := hb (mem_insert_self ..)
    have yy := hb (show y ∈ ({x,y}:Block) by simp)
    by_cases hx : x ∈ A
    · have nhy : y ∉ A := fun hy => hn (mem_union_left _ (two_mem hx hy hxy))
      exact ⟨(x,y),mem_product.mpr ⟨hx,mem_sdiff.mpr ⟨yy,nhy⟩⟩,rfl⟩
    · have hy : y ∈ A := by
        by_contra ny
        exact hn (mem_union_right _ (two_mem (mem_sdiff.mpr ⟨xx,hx⟩) (mem_sdiff.mpr ⟨yy,ny⟩) hxy))
      exact ⟨(y,x),mem_product.mpr ⟨hy,mem_sdiff.mpr ⟨xx,hx⟩⟩,pair_comm ..⟩

lemma cardCover {F : Family} {S : Rows} {B : Block} (v : valid F) (hb : B.card = 6)
    {x y : Point} (ne : x ≠ y) :
    (S.filter fun i => B \ {x,y} ⊆ F i).card =
    mult F S B + deg F S B x + deg F S B y + (distRows F S B {x,y}).card := by
  unfold mult deg distRows
  simp_rw [← sum_count, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : B \ F i = ∅ ↔ F i = B := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => (eq_of_subset_of_card_le h (by rw [v,hb])).symm,fun h => h ▸ Subset.rfl⟩
  have eq : B \ {x,y} ⊆ F i ↔ B \ F i ⊆ {x,y} := by
    constructor <;> intro h z hz <;> by_contra hn <;>
      exact (mem_sdiff.mp hz).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, hn⟩))
  have cover : B \ F i ⊆ {x,y} → B \ F i = ∅ ∨ B \ F i = {x} ∨ B \ F i = {y} ∨ B \ F i = {x,y} := by
    intro hh
    by_cases h1 : x ∈ B \ F i <;> by_cases h2 : y ∈ B \ F i
    · right; right; right; exact Subset.antisymm hh (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
    · right; left; ext z; have ht := @hh z; simp only [mem_insert, mem_singleton] at ht ⊢; grind
    · right; right; left; ext z; have ht := @hh z; simp only [mem_insert, mem_singleton] at ht ⊢; grind
    · left; apply eq_empty_iff_forall_notMem.mpr; intro z hz
      have ht := hh hz; simp only [mem_insert, mem_singleton] at ht; grind
  simp only [eq, ← he]
  generalize B \ F i = t at *
  by_cases sub : t ⊆ ({x,y} : Block)
  · rcases cover sub with e|e|e|e <;> subst t <;> simp [ne, ne.symm, Finset.ext_iff] <;> grind
  · have h0 : t ≠ ∅ := by intro e; rw [e] at sub; simp at sub
    have h1 : t ≠ {x} := by intro e; rw [e] at sub; simp at sub
    have h2 : t ≠ {y} := by intro e; rw [e] at sub; simp at sub
    have h3 : t ≠ {x,y} := by intro e; rw [e] at sub; simp at sub
    simp [sub,h0,h1,h2,h3]

theorem hasTwo {F : Family} {S : Rows} {B P : Block} (v : valid F) (b6 : B.card = 6)
    (hp : P.card = 2) (ex : 0 < (distRows F S B P).card) :
    2 ≤ ((S.filter fun j => B \ P ⊆ F j).biUnion fun j => F j \ B).card := by
  obtain ⟨j,hj⟩ := card_pos.mp ex
  obtain ⟨hj,e⟩ := mem_filter.mp hj
  have hs : B \ P ⊆ F j := by
    intro x hx; by_contra hn
    exact (mem_sdiff.mp hx).2 (e ▸ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hn⟩ : x ∈ B \ F j))
  have sub : F j \ B ⊆ ((S.filter fun k => B \ P ⊆ F k).biUnion fun k => F k \ B) :=
    fun x hx => mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hs⟩,hx⟩
  have hh := card_le_card sub
  rw [Inc.exterior_size b6 (v j),e,hp] at hh
  exact hh
end P001
