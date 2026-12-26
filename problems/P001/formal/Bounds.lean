import Combined
open Finset
namespace P001
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {F : Family} {B : Block} {S : Rows} {i : Index}

lemma single_bound (v : valid F) (hi : i ∈ S) (m : mult F S (F i) = 1)
    (s : ℕ) (hs : S.card ≤ s) (s16 : s ≤ 16)
    (small : (pos F S (F i)).card = 6 → (many F S (F i)).card = 0 →
      rowLoss F S (F i) ≤ 7*10272) :
    let a := (pos F S (F i)).card
    let w := (many F S (F i)).card
    let r := (edges F S (F i)).card
    7 * Parity.twice s a w r ≤ 2 * rowLoss F S (F i) := by
  dsimp only
  have b6 := v i
  have u := high_core v b6 (Or.inl m) (fun _ hp =>
    (low_core v b6 hp (Or.inl m) (hs.trans s16) s hs s16).2.2.1)
  have high :
      7 * (648*(pos F S (F i)).card + (if (pos F S (F i)).card = 0 then 0 else 24) +
        (if (pos F S (F i)).card = 6 ∧ (many F S (F i)).card = 0 then 120 else 0))
          ≤ highLoss F S (F i) := by
    simp only [ite_eq_left m] at u
    split_ifs with h h' h'
    · omega
    · simpa only [ite_eq_left h,Nat.add_zero] using u.1
    · rcases u.2 m h'.1 h'.2 with hb | ⟨p,hp,hb⟩
      · simpa only [ite_eq_right h] using hb
      · exact False.elim (not_lt_of_ge hb (pair_small v b6 m h'.1 (small h'.1 h'.2) p hp))
    · simpa only [ite_eq_right h,Nat.add_zero] using u.1
  have t := loss_positive v b6 (Or.inl m)
  have c := loss_cross v b6 (Or.inl m)
  have z := (zero_s v hi m s hs).2
  have hk : (holes F S (F i)).card = (zeros F S (F i)).card.choose 2 - (edges F S (F i)).card := by
    unfold holes; rw [card_sdiff_of_subset (edge_sub ..),card_powersetCard]
  simp only [ite_eq_left m,hk,zero_size F S b6,choose_C] at t c z
  unfold rowLoss Parity.twice
  dsimp only
  rw [pair_partition (pos_sub F S (F i))]
  unfold zeros at z c
  clear u
  omega

def floorL (s : ℕ) : ℕ := if s=4 then 14292 else if s=7 then 10272 else
  if s=16 then 7459 else 9372

def sizeOK (s : ℕ) := s = 4 ∨ s = 7 ∨ s = 10 ∨ s = 13 ∨ s = 16

lemma numeric_d (a s L : ℕ) (ha : a ≤ 6) (ok : sizeOK s)
    (bd : 7 * Parity.duplicate s a ≤ L) : 7*floorL s ≤ L ∧ (s=7 → 7*10272 < L) := by
  have ht := Parity.duplicates ⟨a,by omega⟩
  dsimp only at ht
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> simp [floorL] <;> omega

lemma numeric_s (a w r s L : ℕ) (ha : a ≤ 6) (hw : w ≤ a) (hr : r ≤ Parity.C (6-a))
    (fit : a+w+r < s) (ok : sizeOK s)
    (bd : (a=6 → w=0 → L ≤ 7*10272) → 7 * Parity.twice s a w r ≤ 2 * L) :
    7*floorL s ≤ L ∧ (s=7 → L ≤ 7*10272 → a=6) := by
  by_cases hh : a=6 ∧ w=0 ∧ 7*10272 < L
  · rcases ok with rfl|rfl|rfl|rfl|rfl <;> simp [floorL] <;> omega
  have h := bd (by omega)
  have hr' : r ≤ 15 := by
    have al : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
    rcases al with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Parity.C] at hr <;> omega
  have ht := Parity.singles ⟨a,by omega⟩ ⟨w,by omega⟩ ⟨r,by omega⟩
  simp only [Parity.row] at ht
  have eq7 : s=7 → L ≤ 7*10272 → a=6 := by
    intro eq small
    subst s
    have y := ht.2.1 hw hr fit
    exact (y.2 trivial (by omega)).1
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> simp [floorL] <;> omega

theorem per_row (v : valid F) (hi : i ∈ S) (m : mult F S (F i) = 1 ∨ mult F S (F i) = 2)
    (s : ℕ) (hs : S.card ≤ s) (ok : sizeOK s) :
    7 * floorL s ≤ rowLoss F S (F i) ∧
    (s=7 → rowLoss F S (F i) ≤ 7*10272 → ∃ U : Block, U.card=7 ∧ ∀ x ∈ U, U.erase x ∈ S.image F) := by
  have s16 : s ≤ 16 := by unfold sizeOK at ok; omega
  have ha := (card_le_card (pos_sub F S (F i))).trans (v i).le
  rcases m with m | m
  · have hr := card_le_card (edge_sub F S (F i))
    rw [card_powersetCard,zero_size F S (v i),choose_C] at hr
    have h := numeric_s _ _ _ s (rowLoss F S (F i)) ha (card_le_card (many_sub ..)) hr
      (zero_s v hi m s hs).1 ok (single_bound v hi m s hs s16)
    exact ⟨h.1,fun h7 small => rigid_local v (v i) m (h.2 h7 small) small⟩
  · have h := numeric_d _ s _ ha ok (double_bound v (v i) m s hs s16)
    exact ⟨h.1,fun h7 small => False.elim ((not_lt_of_ge small) (h.2 h7))⟩
end P001
