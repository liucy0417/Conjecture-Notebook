import Bounds
open Finset
namespace P001

private lemma finish_arithmetic (h t k L o : ℕ) (sz : k+3*h ≤ 16)
    (sm : k ≤ 1 → t ≤ 7873) (bd : 21*t+L ≤ k*(7*92064))
    (red : o ≤ t + h*86848)
    (estimate : ∀ s : ℕ, k ≤ s → sizeOK s → k*(7*floorL s) ≤ L) :
    o ≤ 451392 ∧ (451392 ≤ o → h=3 ∧ k=7 ∧ L=7*(7*10272)) := by
  have hc : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · have e := estimate 16 (by omega) (by unfold sizeOK; omega)
    change k*(7*7459) ≤ L at e
    omega
  · have e := estimate 13 (by omega) (by unfold sizeOK; omega)
    change k*(7*9372) ≤ L at e
    omega
  · have e := estimate 10 (by omega) (by unfold sizeOK; omega)
    change k*(7*9372) ≤ L at e
    omega
  · have e := estimate 7 (by omega) (by unfold sizeOK; omega)
    change k*(7*10272) ≤ L at e
    omega
  · have e := estimate 4 (by omega) (by unfold sizeOK; omega)
    change k*(7*14292) ≤ L at e
    omega
  · omega

theorem sharp (F : Family) (v : valid F) : outcomes F ≤ 451392 ∧
    (451392 ≤ outcomes F → (types F).card = 3 ∧ (light F).card = 7 ∧
    ∃ U : Block, U.card = 7 ∧ ∀ x ∈ U, U.erase x ∈ (light F).image F) := by
  let loss := fun i => rowLoss F (light F) (F i)
  have localBound := fun (i : Index) (hi : i ∈ light F) => per_row v hi (light_mult F i hi)
  have h := finish_arithmetic _ _ _ _ _ (light_size F) (tiny F (light F) v)
    (overall F (light F) v) (reduction F v) (fun s hs ok =>
      lower_sum (light F) loss _ (fun i hi => (localBound i hi s hs ok).1))
  refine ⟨h.1, fun t => ?_⟩
  obtain ⟨h3,h7,hsum⟩ := h.2 t
  refine ⟨h3,h7,?_⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (light F).card by omega)
  have ok : sizeOK 7 := Or.inr (Or.inl rfl)
  have he := lower_sum ((light F).erase i) loss (7*10272)
    (fun j hj => (localBound j (mem_of_mem_erase hj) 7 h7.le ok).1)
  rw [card_erase_of_mem hi,h7] at he
  apply (localBound i hi 7 h7.le ok).2 rfl
  change loss i ≤ 7*10272
  have eq : (∑ j ∈ (light F).erase i, loss j) + loss i = 7*(7*10272) :=
    (sum_erase_add (light F) loss hi).trans hsum
  omega

/-- Exact optimum for 16 distinct blue indices, allowing repeated red blocks. -/
theorem maximum : (∀ F : Family, valid F → outcomes F ≤ 451392) ∧
    (∃ F : Family, valid F ∧ outcomes F = 451392) := by
  obtain ⟨F, v, e⟩ := attainable
  exact ⟨fun G h => (sharp G h).1, F, v, le_antisymm (sharp F v).1 e⟩

theorem public_example : valid v02 ∧ outcomes v02 = 451392 :=
  ⟨v02_valid,le_antisymm (sharp v02 v02_valid).1 v02_lower⟩

/-- All equality cases, including multiplicities and intersection constraints. -/
theorem optimizers (F : Family) (v : valid F) :
    outcomes F = 451392 ↔
      ∃ U X Y Z : Block, U.card = 7 ∧ X.card = 6 ∧ Y.card = 6 ∧ Z.card = 6 ∧
        separated U X Y Z ∧ (∀ x ∈ U, mult F univ (U.erase x) = 1) ∧
        mult F univ X = 3 ∧ mult F univ Y = 3 ∧ mult F univ Z = 3 := by
  rw [← classification_from (fun G h => (sharp G h).2) F v]
  exact ⟨fun h => h.ge,fun h => le_antisymm (sharp F v).1 h⟩

#print axioms maximum
#print axioms public_example
#print axioms optimizers
end P001
