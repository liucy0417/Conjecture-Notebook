import Core
open Finset
namespace P001

/- The high draws at a fixed block are the block itself and its one-point
   replacements. We only need the inclusion of this list, with no repeats. -/

private def swapAt (B : Block) (x y : Point) : Block := insert y (B.erase x)

private theorem card_out {B : Block} (b6 : B.card = 6) : (outside B).card = 27 := by
  rw [outside, card_sdiff_of_subset (subset_univ _), card_fin, b6]

private theorem not_in {B : Block} {y : Point} (hy : y ∈ outside B) : y ∉ B :=
  (mem_sdiff.mp hy).2

private theorem swap_size {B : Block} {x y : Point} (b6 : B.card = 6)
    (hx : x ∈ B) (hy : y ∈ outside B) : (swapAt B x y).card = 6 := by
  rw [swapAt, card_insert_of_notMem (notMem_mono (erase_subset _ _) (not_in hy)),
    card_erase_of_mem hx, b6]

private theorem swap_drop {B : Block} {x y : Point} (hx : x ∈ B) (hy : y ∈ outside B) :
    B \ swapAt B x y = {x} := by
  ext i
  simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton, swapAt]
  by_cases hi : i = x
  · subst i
    have hxy : x ≠ y := fun h => not_in hy (h ▸ hx)
    simp [hxy, hx]
  · simp [hi]; tauto

private theorem swap_gain {B : Block} (x : Point) {y : Point} (hy : y ∈ outside B) :
    swapAt B x y \ B = {y} := by
  ext i
  simp only [mem_sdiff, swapAt, mem_insert, mem_erase, mem_singleton]
  by_cases hi : i = y
  · subst i; simp [not_in hy]
  · simp [hi]

private theorem swap_high {B : Block} {x : Point} (b6 : B.card = 6)
    (hx : x ∈ B) (y : Point) : 5 ≤ hits B (swapAt B x y) := by
  have h : B.erase x ⊆ swapAt B x y ∩ B :=
    subset_inter (subset_insert _ _) (erase_subset _ _)
  simpa [card_erase_of_mem hx, b6, hits] using card_le_card h

private theorem high_sum {F : Family} {S : Rows} {B : Block} (b6 : B.card = 6) :
    hiLoss (high F S B).card +
      (∑ x ∈ B, ∑ y ∈ outside B, hiLoss (high F S (swapAt B x y)).card) ≤
        highLoss F S B := by
  let g : Point × Point → Block := fun p => swapAt B p.1 p.2
  let R := B ×ˢ outside B
  have inj : Set.InjOn g ↑R := by
    rintro ⟨x,y⟩ h ⟨u,v⟩ k eq
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp k
    change swapAt B x y = swapAt B u v at eq
    apply Prod.ext
    · exact singleton_inj.mp ((swap_drop hx hy).symm.trans
        ((congrArg (fun T => B \ T) eq).trans (swap_drop hu hv)))
    · exact singleton_inj.mp ((swap_gain x hy).symm.trans
        ((congrArg (fun T => T \ B) eq).trans (swap_gain u hv)))
  have hnot : B ∉ R.image g := by
    intro h
    obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp h
    have hy : y ∈ outside B := (mem_product.mp hxy).2
    apply not_in hy
    rw [← he]
    exact mem_insert_self _ _
  have incl : insert B (R.image g) ⊆ draws.filter fun d => 5 ≤ hits B d := by
    intro d hd
    rcases mem_insert.mp hd with eq | h
    · subst d; exact mem_filter.mpr ⟨mem_draws.mpr b6, by simp [hits, b6]⟩
    · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact mem_filter.mpr ⟨mem_draws.mpr (swap_size b6 hx hy), swap_high b6 hx y⟩
  have h := sum_le_sum_of_subset (f := fun d => hiLoss (high F S d).card) incl
  rw [sum_insert hnot, sum_image inj] at h
  unfold R at h
  rw [sum_product] at h
  exact h

private theorem at_least_mult {F : Family} {S : Rows} {B d : Block}
    (hd : 5 ≤ hits B d) : mult F S B ≤ (high F S d).card := by
  apply card_le_card
  intro j hj
  obtain ⟨h,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h, he.symm ▸ hd⟩

private theorem plus_one {F : Family} {S : Rows} {B d : Block} {x : Point}
    (b6 : B.card = 6) (hx : x ∈ pos F S B) (hd : 5 ≤ hits B d) (hin : B.erase x ⊆ d) :
    mult F S B + 1 ≤ (high F S d).card := by
  obtain ⟨hxB,hpos⟩ := mem_filter.mp hx
  obtain ⟨j,hj⟩ := card_pos.mp hpos
  obtain ⟨hjs,he⟩ := mem_filter.mp hj
  have hjn : j ∉ S.filter fun i => F i = B := by
    intro h
    rw [(mem_filter.mp h).2] at he
    simp at he
  have hsub : B.erase x ⊆ F j := by
    intro i hi
    by_contra hno
    have h : i ∈ B \ F j := mem_sdiff.mpr ⟨(mem_erase.mp hi).2,hno⟩
    rw [he] at h
    exact (mem_erase.mp hi).1 (mem_singleton.mp h)
  have hhit : 5 ≤ hits (F j) d := by
    simpa [hits,card_erase_of_mem hxB,b6] using card_le_card (subset_inter hin hsub)
  have hi : insert j (S.filter fun i => F i = B) ⊆ high F S d := by
    intro i h
    rcases mem_insert.mp h with h | h
    · subst i; exact mem_filter.mpr ⟨hjs,hhit⟩
    · obtain ⟨h,eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h,eq.symm ▸ hd⟩
  simpa [card_insert_of_notMem hjn, mult] using card_le_card hi

private theorem base_high {F : Family} {S : Rows} {B : Block} (b6 : B.card = 6)
    (base bump : ℕ) (hb : ∀ z, mult F S B ≤ z → base ≤ hiLoss z)
    (hp : ∀ z, mult F S B + 1 ≤ z → base + bump ≤ hiLoss z) :
    163*base + 27*bump*(pos F S B).card + (if (pos F S B).card = 0 then 0 else bump) ≤
      highLoss F S B := by
  have hd : 5 ≤ hits B B := by simp [hits,b6]
  have hB : base + (if (pos F S B).card = 0 then 0 else bump) ≤ hiLoss (high F S B).card := by
    split
    · rw [add_zero]
      exact hb _ (at_least_mult hd)
    · rename_i h
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact hp _ (plus_one b6 hx hd (erase_subset _ _))
  have hxy : (∑ x ∈ B, ∑ _y ∈ outside B,
      (base + if 0 < deg F S B x then bump else 0)) ≤
      ∑ x ∈ B, ∑ y ∈ outside B, hiLoss (high F S (swapAt B x y)).card := by
    refine sum_le_sum fun x hx => sum_le_sum fun y _ => ?_
    split
    · rename_i h
      exact hp _ (plus_one b6 (mem_filter.mpr ⟨hx,h⟩) (swap_high b6 hx y) (subset_insert _ _))
    · rw [add_zero]; exact hb _ (at_least_mult (swap_high b6 hx y))
  have htotal := (Nat.add_le_add hB hxy).trans (high_sum b6)
  have hcount : (∑ x ∈ B, if 0 < deg F S B x then bump else 0) = (pos F S B).card*bump := by
    rw [← sum_filter]
    simp [pos]
  have h : (∑ x ∈ B, ∑ _y ∈ outside B,
      (base + if 0 < deg F S B x then bump else 0)) =
        162*base + 27*bump*(pos F S B).card := by
    rw [sum_comm]
    simp only [sum_add_distrib, sum_const, hcount, b6, card_out b6]
    ring
  rw [h] at htotal
  omega

private theorem one_change {F : Family} {S : Rows} {B : Block} {x : Point}
    (v : valid F) (b6 : B.card = 6) (hx : x ∈ pos F S B) :
    ∃ y ∈ outside B, swapAt B x y ∈ S.image F := by
  obtain ⟨j,hj⟩ := card_pos.mp (mem_filter.mp hx).2
  obtain ⟨hjs,he⟩ := mem_filter.mp hj
  have h1 := card_sdiff_add_card_inter B (F j)
  have h2 := card_sdiff_add_card_inter (F j) B
  rw [he, card_singleton, b6] at h1
  rw [inter_comm, v j] at h2
  have h : (F j \ B).card = 1 := by omega
  obtain ⟨y,hy⟩ := card_eq_one.mp h
  have hyout : y ∈ outside B := by
    have hm : y ∈ F j \ B := by rw [hy]; exact mem_singleton_self _
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hm).2⟩
  refine ⟨y,hyout,mem_image.mpr ⟨j,hjs,?_⟩⟩
  ext i
  have hmiss := (Finset.ext_iff.mp he i)
  have hadd := (Finset.ext_iff.mp hy i)
  simp only [swapAt,mem_sdiff,mem_singleton,mem_insert,mem_erase] at *
  tauto

theorem all_swaps {F : Family} {S : Rows} {B : Block}
    (v : valid F) (b6 : B.card = 6) (ha : (pos F S B).card = 6)
    (cover : ∀ P ∈ powersetCard 2 B,
      2 ≤ ((S.filter fun j => B \ P ⊆ F j).biUnion fun j => F j \ B).card →
        816 ≤ pairLoss F S B P)
    (small : ∀ P ∈ powersetCard 2 B, pairLoss F S B P < 816) :
    ∃ y ∈ outside B, ∀ x ∈ B, insert y (B.erase x) ∈ S.image F := by
  have hp : pos F S B = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pos F S B).card by omega)
  obtain ⟨y,hy,hxy⟩ := one_change v b6 hx
  refine ⟨y,hy,?_⟩
  intro u hu
  by_cases he : u = x
  · subst u; exact hxy
  obtain ⟨z,hz,huz⟩ := one_change v b6 (show u ∈ pos F S B by rw [hp]; exact hu)
  by_cases he' : z = y
  · subst z; exact huz
  have hxb : x ∈ B := (mem_filter.mp hx).1
  have hP : ({u,x} : Block) ∈ powersetCard 2 B :=
    mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hxb⟩,card_pair he⟩
  have help (i j : Point) (hi : i ∈ ({u,x} : Block)) (hj : j ∈ outside B)
      (hr : swapAt B i j ∈ S.image F) :
      j ∈ ((S.filter fun k => B \ {u,x} ⊆ F k).biUnion fun k => F k \ B) := by
    obtain ⟨k,hk,hk'⟩ := mem_image.mp hr
    apply mem_biUnion.mpr
    refine ⟨k,mem_filter.mpr ⟨hk, ?_⟩,?_⟩
    · rw [hk']
      intro a ha'
      obtain ⟨ha1,ha2⟩ := mem_sdiff.mp ha'
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => ha2 (h.symm ▸ hi),ha1⟩)
    · rw [hk',swap_gain i hj]; exact mem_singleton_self _
  have hy' := help x y (by simp) hy hxy
  have hz' := help u z (by simp) hz huz
  have hcount := card_le_card (insert_subset_iff.mpr ⟨hz',singleton_subset_iff.mpr hy'⟩)
  rw [card_pair he'] at hcount
  exact False.elim ((Nat.not_le.mpr (small _ hP)) (cover _ hP hcount))

private theorem seven_high {F : Family} {S : Rows} {B : Block} {y : Point}
    (b6 : B.card = 6) (mb : mult F S B = 1)
    (hy : y ∈ outside B) (all : ∀ x ∈ B, swapAt B x y ∈ S.image F) :
    7 ≤ (high F S B).card ∧ ∀ x ∈ B, 7 ≤ (high F S (swapAt B x y)).card := by
  let R := insert B (B.image fun x => swapAt B x y)
  have hnot : B ∉ B.image (fun x => swapAt B x y) := by
    intro h
    obtain ⟨x,_,he⟩ := mem_image.mp h
    apply not_in hy
    rw [← he]
    exact mem_insert_self _ _
  have inj : Set.InjOn (fun x => swapAt B x y) ↑B := by
    intro x hx u hu he
    exact singleton_inj.mp ((swap_drop hx hy).symm.trans
      ((congrArg (fun T => B \ T) he).trans (swap_drop hu hy)))
  have rc : R.card = 7 := by
    rw [show R = insert B (B.image fun x => swapAt B x y) from rfl, card_insert_of_notMem hnot,
      card_image_of_injOn inj,b6]
  have cover : ∀ d ∈ R, d ⊆ insert y B ∧ d.card = 6 ∧ d ∈ S.image F := by
    intro d hd
    rcases mem_insert.mp hd with eq | hd
    · subst d
      have h : 0 < (S.filter fun j => F j = B).card := by unfold mult at mb; omega
      obtain ⟨i,hi⟩ := card_pos.mp h
      exact ⟨subset_insert _ _, b6, mem_image.mpr ⟨i,mem_filter.mp hi⟩⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact ⟨insert_subset_insert y (erase_subset _ _),swap_size b6 hx hy,all x hx⟩
  have help : ∀ d ∈ R, 7 ≤ (high F S d).card := by
    intro d hd
    obtain ⟨hd',d6,_⟩ := cover d hd
    have hs : R ⊆ (high F S d).image F := by
      intro t ht
      obtain ⟨ht',t6,him⟩ := cover t ht
      obtain ⟨i,hi,he⟩ := mem_image.mp him
      have hu := card_le_card (union_subset hd' ht')
      rw [card_insert_of_notMem (not_in hy),b6] at hu
      have hdi := card_inter_add_card_union d t
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,he⟩
      rw [he,hits]
      omega
    rw [← rc]
    exact (card_le_card hs).trans card_image_le
  exact ⟨help _ (mem_insert_self _ _), fun x hx =>
    help _ (mem_insert_of_mem (mem_image_of_mem _ hx))⟩

private theorem common_bonus {F : Family} {S : Rows} {B : Block} {y : Point}
    (b6 : B.card = 6) (mb : mult F S B = 1) (ha : (pos F S B).card = 6)
    (hy : y ∈ outside B) (all : ∀ x ∈ B, swapAt B x y ∈ S.image F) :
    28224 ≤ highLoss F S B := by
  obtain ⟨hB,hxy⟩ := seven_high b6 mb hy all
  have hp : pos F S B = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have htop : 288 ≤ hiLoss (high F S B).card := by rw [hiLoss, ite_eq_left hB]
  have hsum : (∑ _x ∈ B, ∑ t ∈ outside B, (168 + if t = y then 120 else 0)) ≤
      ∑ x ∈ B, ∑ t ∈ outside B, hiLoss (high F S (swapAt B x t)).card := by
    refine sum_le_sum fun x hx => sum_le_sum fun t _ => ?_
    by_cases ht : t = y
    · subst t; rw [ite_eq_left rfl, hiLoss, ite_eq_left (hxy x hx)]
    · rw [ite_eq_right ht, add_zero]
      have hm := plus_one b6 (show x ∈ pos F S B by rw [hp]; exact hx)
        (swap_high b6 hx t) (subset_insert _ _)
      unfold hiLoss; split_ifs <;> omega
  have htot := (Nat.add_le_add htop hsum).trans (high_sum b6)
  have hone : (∑ x ∈ outside B, if x = y then 120 else 0) = 120 := by
    rw [sum_eq_single_of_mem y hy (by intro i _ hi; exact ite_eq_right hi), ite_eq_left rfl]
  simpa [sum_add_distrib, b6, card_out b6, hone] using htot

theorem high_core {F : Family} {S : Rows} {B : Block} (v : valid F) (b6 : B.card = 6)
    (m : mult F S B = 1 ∨ mult F S B = 2)
    (cover : ∀ P ∈ powersetCard 2 B,
      2 ≤ ((S.filter fun j => B \ P ⊆ F j).biUnion fun j => F j \ B).card →
        816 ≤ pairLoss F S B P) :
    let a := (pos F S B).card
    let w := (many F S B).card
    let z := if mult F S B = 1 then 648*a + (if a = 0 then 0 else 24)
      else 3912 + 216*a + (if a = 0 then 0 else 8)
    7*z ≤ highLoss F S B ∧
      (mult F S B = 1 → a = 6 → w = 0 →
        (7*(z+120) ≤ highLoss F S B ∨ ∃ P ∈ powersetCard 2 B, 816 ≤ pairLoss F S B P)) := by
  dsimp only
  constructor
  · rcases m with h | h
    · have H := base_high (F := F) (S := S) b6 0 168 (fun _ _ => Nat.zero_le _)
        (by intro z hz; unfold hiLoss; split_ifs <;> omega)
      rw [ite_eq_left h]; split_ifs at * <;> omega
    · have H := base_high (F := F) (S := S) b6 168 56
        (by intro z hz; unfold hiLoss; split_ifs <;> omega)
        (by intro z hz; unfold hiLoss; split_ifs <;> omega)
      rw [ite_eq_right (by omega)]; split_ifs at * <;> omega
  · intro hm ha _
    by_cases big : ∃ P ∈ powersetCard 2 B, 816 ≤ pairLoss F S B P
    · exact Or.inr big
    · have small : ∀ P ∈ powersetCard 2 B, pairLoss F S B P < 816 :=
        fun P hP => Nat.lt_of_not_ge (fun h => big ⟨P,hP,h⟩)
      obtain ⟨y,hy,hall⟩ := all_swaps v b6 ha cover small
      left
      rw [ite_eq_left hm, ha]
      exact common_bonus b6 hm ha hy hall

end P001
