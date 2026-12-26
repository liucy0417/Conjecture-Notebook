import Counting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset
namespace P001

theorem sum_swap_filtered {α β : Type} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] [∀ b, DecidablePred (fun a => p a b)]
    (f : α → ℕ) :
    (∑ a ∈ A, (B.filter (p a)).card * f a) =
      ∑ b ∈ B, ∑ a ∈ A with p a b, f a := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=B)]
  refine sum_congr rfl ?_
  intro a _
  rw [← sum_filter, sum_const_nat (m:=f a) (fun _ _ => rfl)]

theorem point_budget (z y : ℕ) (hz : z ≤ 16) (hy : y ≤ 16) :
    21 * weight z y + (z * hiLoss z + y * (7 * fourLoss z y)) ≤
        z * 336 + y * 112 := by
  have h : ∀ i j : Fin 17, 21 * weight i.val j.val +
      (i.val * hiLoss i.val + j.val * (7 * fourLoss i.val j.val)) ≤
      i.val * 336 + j.val * 112 := by decide +kernel
  exact h ⟨z,by omega⟩ ⟨y,by omega⟩

theorem overall (F : Family) (S : Rows) (v : valid F) :
    21 * total F S + ∑ i ∈ S, rowLoss F S (F i) ≤ S.card * (7*92064) := by
  have sc : S.card ≤ 16 := by
    simpa [Index] using card_le_card (subset_univ S)
  have est := sum_le_sum (s:=draws) (f:=fun d =>
      21 * score F S d + ((high F S d).card * hiLoss (high F S d).card +
      (four F S d).card * (7 * lo4 F S d))) (g:=fun d =>
      (high F S d).card * 336 + (four F S d).card * 112)
      (fun d _ => point_budget _ _ (le_trans (card_filter_le ..) sc) (le_trans (card_filter_le ..) sc))
  simp only [sum_add_distrib, ← mul_sum] at est
  have ah : (∑ d ∈ draws, (high F S d).card * hiLoss (high F S d).card) =
      ∑ i ∈ S, highLoss F S (F i) :=
    sum_swap_filtered draws S (fun d i => 5 ≤ hits (F i) d) _
  have af : (∑ d ∈ draws, (four F S d).card * (7 * lo4 F S d)) =
      ∑ i ∈ S, 7 * ∑ p ∈ powersetCard 2 (F i), pairLoss F S (F i) p := by
    unfold four
    rw [sum_swap_filtered draws S (fun d i => hits (F i) d = 4) (fun d => 7 * lo4 F S d)]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, pair_reindex F S _ (v i)]
  have b1 : (∑ d ∈ draws, (high F S d).card * 336) = S.card * (163*336) := by
    unfold high
    rw [sum_swap_filtered draws S (fun d i => 5 ≤ hits (F i) d) (fun _ => 336)]
    exact sum_const_nat fun i _ => by simp [high_six (F i) (v i)]
  have b2 : (∑ d ∈ draws, (four F S d).card * 112) = S.card * (5265*112) := by
    unfold four
    rw [sum_swap_filtered draws S (fun d i => hits (F i) d = 4) (fun _ => 112)]
    exact sum_const_nat fun i _ => by simp [four_six (F i) (v i)]
  rw [ah,af,b1,b2] at est
  unfold total rowLoss
  rw [sum_add_distrib]
  rw [← Nat.left_distrib] at est
  exact est

theorem tiny (F : Family) (S : Rows) (v : valid F) (h : S.card ≤ 1) :
    total F S ≤ 7873 := by
  have est : total F S ≤ ∑ d ∈ draws, ((high F S d).card * 16 + (four F S d).card * 1) := by
    apply sum_le_sum
    intro d _
    have rc : (four F S d).card ≤ S.card := card_filter_le ..
    unfold score weight; split <;> omega
  unfold high four at est
  rw [sum_add_distrib, sum_swap_filtered draws S (fun d i => 5 ≤ hits (F i) d) (fun _ => 16),
    sum_swap_filtered draws S (fun d i => hits (F i) d = 4) (fun _ => 1)] at est
  have a : (∑ i ∈ S, ∑ _d ∈ draws with 5 ≤ hits (F i) _d, 16) = S.card * (163*16) :=
    sum_const_nat fun i _ => by simp [high_six (F i) (v i)]
  have b : (∑ i ∈ S, ∑ _d ∈ draws with hits (F i) _d = 4, 1) = S.card * 5265 :=
    sum_const_nat fun i _ => by simp [four_six (F i) (v i)]
  omega

def types (F : Family) := (univ.image F).filter fun B => 3 ≤ mult F univ B
def light (F : Family) := univ.filter fun i => F i ∉ types F

theorem light_size (F : Family) : (light F).card + 3*(types F).card ≤ 16 := by
  have h : 3*(types F).card ≤ ∑ B ∈ types F, mult F univ B := by
    have := sum_le_sum (s:=types F) (f:=fun _ => (3:ℕ)) (g:=fun B => mult F univ B)
      (fun B hB => (mem_filter.mp hB).2)
    simpa [mul_comm] using this
  unfold mult at h
  rw [sum_card_fiberwise_eq_card_filter] at h
  have eq := card_filter_add_card_filter_not (s:=univ) (fun i => F i ∈ types F)
  rw [card_fin] at eq
  unfold light
  omega

theorem light_mult (F : Family) (i : Index) (hi : i ∈ light F) :
    mult F (light F) (F i) = 1 ∨ mult F (light F) (F i) = 2 := by
  have pos : 0 < mult F (light F) (F i) :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hi' := (mem_filter.mp hi).2
  have lt : ¬ 3 ≤ mult F univ (F i) :=
    fun h => hi' (mem_filter.mpr ⟨mem_image_of_mem F (mem_univ i),h⟩)
  have le : mult F (light F) (F i) ≤ mult F univ (F i) :=
    card_le_card (filter_subset_filter _ (subset_univ (light F)))
  omega

theorem reduction (F : Family) (v : valid F) :
    outcomes F ≤ total F (light F) + (types F).card * 86848 := by
  rw [outcomes_total]
  let pay := fun (d B : Block) => if 4 ≤ hits B d then 16 else 0
  have m : ∀ d : Block, score F univ d ≤ score F (light F) d + ∑ B ∈ types F, pay d B := by
    intro d
    by_cases h : ∃ B ∈ types F, 4 ≤ hits B d
    · obtain ⟨B,hB,hb⟩ := h
      have py : 16 ≤ ∑ X ∈ types F, pay d X := by
        have hh := single_le_sum (f:=pay d) (fun _ _ => Nat.zero_le _) hB
        simpa [pay,hb] using hh
      unfold score weight
      split <;> omega
    · have no : ∀ i, 4 ≤ hits (F i) d → F i ∉ types F := fun i he hi => h ⟨F i,hi,he⟩
      have y : four F univ d = four F (light F) d := by
        ext i; simp only [light, four, mem_univ, mem_filter, true_and]
        exact ⟨fun h => ⟨no i (by omega),h⟩,And.right⟩
      have z : high F univ d = high F (light F) d := by
        ext i; simp only [light, high, mem_univ, mem_filter, true_and]
        exact ⟨fun h => ⟨no i (by omega),h⟩,And.right⟩
      unfold score; rw [z,y]; exact Nat.le_add_right ..
  have h := sum_le_sum (s:=draws) (fun d _ => m d)
  rw [sum_add_distrib, sum_comm (s:=draws) (t:=types F)] at h
  have b : ∀ B ∈ types F, (∑ d ∈ draws, pay d B) = 86848 := by
    intro B hB
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    unfold pay
    rw [←sum_filter, sum_const_nat (m:=16) (fun _ _ => rfl), count_atLeast _ (Or.inl (v i)), v i]
    decide
  rw [sum_const_nat b] at h
  exact h
end P001
