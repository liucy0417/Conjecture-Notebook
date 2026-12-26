import Core
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset
namespace P001.Graph
def degree (E : Finset Block) (x : Point) := (E.filter fun p => x ∈ p).card

lemma hand {V : Block} {E : Finset Block} (sub : E ⊆ powersetCard 2 V) :
    (∑ x ∈ V, degree E x) = 2*E.card := by
  unfold degree
  simp_rw [← sum_count]
  rw [sum_comm]
  have h : ∀ p ∈ E, (∑ x ∈ V, if x ∈ p then 1 else 0) = 2 := by
    intro p hp
    obtain ⟨h,c⟩ := mem_powersetCard.mp (sub hp)
    rw [sum_count, show V.filter (fun x => x ∈ p) = p by ext x; simp [and_iff_right_of_imp (@h x)],c]
  rw [sum_const_nat h, mul_comm]

lemma complete {V : Block} {x : Point} (hx : x ∈ V) :
    degree (powersetCard 2 V) x = V.card-1 := by
  have eq : ((powersetCard 2 V).filter fun p => x ∈ p) =
      ((powersetCard 2 V).filter fun p => hits {x} p = 1) := by
    ext p
    have e : hits {x} p = if x ∈ p then 1 else 0 := by
      unfold hits
      rw [inter_comm]
      by_cases h : x ∈ p
      · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h)]; simp [h]
      · have : Disjoint ({x} : Block) p := by simpa using h
        simp [disjoint_iff_inter_eq_empty.mp this, h]
    simp only [mem_filter, e]; split <;> simp_all
  unfold degree
  rw [eq, count_hits V {x} (singleton_subset_iff.mpr hx) 2 1 (by decide)]
  simp

lemma little {V : Block} {R P : Block} (hR : R ∈ powersetCard 2 V)
    (hP : P ∈ powersetCard 2 V) (ne : R ≠ P) :
    (if (P ∩ R).card = 1 then 1 else 0) =
      ∑ x ∈ V, if x ∈ R then (if x ∈ P then 1 else 0) else 0 := by
  have hr := mem_powersetCard.mp hR
  have hp := mem_powersetCard.mp hP
  rw [← sum_filter, sum_count]
  have eq : (V.filter fun x => x ∈ R).filter (fun x => x ∈ P) = P ∩ R := by
    ext x; simp only [mem_filter, mem_inter]; have := @hr.1 x; tauto
  rw [eq]
  have lt : (P ∩ R).card < 2 := by
    by_contra! bad
    have := eq_of_subset_of_card_le (inter_subset_left : P ∩ R ⊆ P) (by omega)
    have := eq_of_subset_of_card_le (inter_subset_right : P ∩ R ⊆ R) (by omega)
    exact ne (by grind)
  split <;> omega

lemma swap {V : Block} {E : Finset Block} (he : E ⊆ powersetCard 2 V)
    (K : Finset Block) (hk : K = powersetCard 2 V \ E) :
    (∑ R ∈ E, (K.filter fun P => (P ∩ R).card = 1).card) =
      ∑ x ∈ V, degree E x * degree K x := by
  calc
    _ = ∑ R ∈ E, ∑ x ∈ V, if x ∈ R then degree K x else 0 := by
      refine sum_congr rfl ?_
      intro R hr
      rw [← sum_count]
      trans ∑ P ∈ K, ∑ x ∈ V, if x ∈ R then (if x ∈ P then 1 else 0) else 0
      · refine sum_congr rfl ?_
        intro P hp
        rw [hk] at hp
        exact little (he hr) (mem_sdiff.mp hp).1 (fun e => (mem_sdiff.mp hp).2 (e ▸ hr))
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro x _
      by_cases h : x ∈ R
      · simp only [h, ite_true, sum_count, degree]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro x _
      rw [← sum_filter, sum_const_nat (m:=degree K x) (fun _ _ => rfl)]
      rfl

lemma arithmetic (V : Block) (d e : Point → ℕ) (r k : ℕ)
    (hr : ∑ x ∈ V, d x = 2*r) (hk : ∑ x ∈ V, e x = 2*k)
    (hh : ∀ x ∈ V, d x + e x = V.card-1) :
    (∑ x ∈ V, d x * e x) ≤ 2*(2*r*k/V.card) := by
  by_cases h : V.card = 0
  · rw [card_eq_zero.mp h]; simp
  have hn : 0 < V.card := by omega
  have hsum : 2*r + 2*k = V.card * (V.card - 1) := by
    rw [←hr, ←hk, ←sum_add_distrib]
    exact sum_const_nat hh
  let J := ∑ x ∈ V, d x * e x
  let L := ∑ x ∈ V, d x ^ 2
  have hJ : J + L = 2*r*(V.card-1) := by
    unfold J L
    rw [← sum_add_distrib, ←hr, sum_mul]
    refine sum_congr rfl ?_
    intro x hx
    rw [← hh x hx]; ring
  have cs : (2*r)^2 ≤ V.card * L := by
    have := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) d
    simpa [hr, L] using this
  have hpar : L = 2*r + 2 * ∑ x ∈ V, ((d x * (d x - 1))/2) := by
    unfold L
    rw [← hr, mul_sum, ←sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    rcases Nat.even_or_odd (d x) with ⟨u,hu⟩ | ⟨u,hu⟩
    · cases u with
      | zero => simp [hu]
      | succ t =>
        rw [hu, show t.succ+t.succ-1=2*t+1 by omega]
        rw [show t.succ + t.succ = 2*(t+1) by omega, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        ring
    · rw [hu, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      ring
  have heven : J = 2*(J/2) := by rw [mul_assoc] at hJ; omega
  have hb : V.card * J ≤ 4*r*k := by
    have a := congrArg (fun x : ℕ => V.card * x) hJ
    have b := congrArg (fun x : ℕ => 2*r*x) hsum
    nlinarith only [a,b,cs]
  change J ≤ _
  rw [heven]
  apply Nat.mul_le_mul_left
  apply (Nat.le_div_iff_mul_le hn).mpr
  rw [heven] at hb
  nlinarith only [hb]

theorem adjacency {V : Block} {E : Finset Block}
    (he : E ⊆ powersetCard 2 V) (K : Finset Block) (hk : K = powersetCard 2 V \ E) :
    (∑ R ∈ E, (K.filter fun P => (P ∩ R).card = 1).card) ≤
      2 * (2*E.card*K.card / V.card) := by
  rw [swap he K hk]
  apply arithmetic _ _ _ _ _ (hand he) (hand (show K ⊆ _ by rw [hk]; exact sdiff_subset))
  intro x hx
  rw [← complete hx, hk]
  unfold degree
  rw [show ((powersetCard 2 V \ E).filter fun p => x ∈ p) =
      (powersetCard 2 V).filter (fun p => x ∈ p) \ E.filter (fun p => x ∈ p) by
        ext p; simp only [mem_sdiff, mem_filter]; tauto]
  rw [card_sdiff_of_subset (filter_subset_filter _ he)]
  exact Nat.add_sub_of_le (card_le_card (filter_subset_filter _ he))
end P001.Graph
