import Optimum
open Finset
namespace P001
set_option maxRecDepth 4096

/-- A single ticket's gross prize capped at 33 units. This preserves the
    strict threshold of 32 and positivity under the specified fixed rules. -/
def prize (h : ℕ) (b j : Index) : ℕ :=
  if 5 ≤ h ∨ (h = 4 ∧ b = j) then 33
  else if h = 4 then 10 else if b = j then (if h = 3 then 10 else 5) else 0

def payout (F : Family) (b : Index → Index) (d : Block) (j : Index) :=
  ∑ i, prize (hits (F i) d) (b i) j

def guarantee (F : Family) (b : Index → Index) :=
  ∀ d ∈ draws, ∀ j, 0 < payout F b d j

def profits (F : Family) (b : Index → Index) :=
  ((draws ×ˢ (univ : Finset Index)).filter fun q => 32 < payout F b q.1 q.2).card

theorem draw_card : draws.card = 1107568 := by
  calc
    _ = (univ : Block).card.choose 6 := card_powersetCard ..
    _ = Nat.choose 33 6 := congrArg (fun k => Nat.choose k 6) (by simp [Point])
    _ = _ := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide

theorem sample_aux (d : Finset Block) (h : d.card = 1107568) :
    (d ×ˢ (univ : Finset Index)).card = 17721088 := by
  rw [card_product,h]
  simp [Index]

theorem sample_size : (draws ×ˢ (univ : Finset Index)).card = 17721088 :=
  sample_aux _ draw_card

theorem missed (F : Family) (v : valid F) :
    ∃ d ∈ draws, ∀ i, hits (F i) d < 3 := by
  let T := fun i => draws.filter fun d => 3 ≤ hits (F i) d
  have card : ∀ i, (T i).card = 63928 := by
    intro i
    unfold T
    rw [count_step _ 3 (by decide),count_atLeast _ (Or.inl (v i)),v i]
    decide
  have small : (univ.biUnion T).card < draws.card := by
    apply lt_of_le_of_lt card_biUnion_le
    rw [sum_const_nat (m:=63928) (fun i _ => card i),draw_card]
    simp [Index]
  obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨d,hd,fun i => lt_of_not_ge (fun ge => out
    (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hd,ge⟩⟩))⟩

lemma ticket_le (F : Family) (b : Index → Index) (d : Block) (j i : Index) :
    prize (hits (F i) d) (b i) j ≤ payout F b d j :=
  single_le_sum (f:=fun k => prize (hits (F k) d) (b k) j)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem all_blue (F : Family) (v : valid F) (b : Index → Index) :
    guarantee F b ↔ Function.Bijective b := by
  rw [← Finite.surjective_iff_bijective]
  constructor
  · intro hg j
    obtain ⟨d,hd,miss⟩ := missed F v
    have pos := hg d hd j
    by_contra! absent
    have hz : payout F b d j = 0 := by
      apply sum_eq_zero
      intro i _
      have := miss i
      simp [prize,absent i,show ¬ 5 ≤ hits (F i) d by omega,show hits (F i) d ≠ 4 by omega]
    omega
  · intro surj d _ j
    obtain ⟨i,hi⟩ := surj j
    apply lt_of_lt_of_le _ (ticket_le F b d j i)
    rw [hi]
    simp [prize]
    split_ifs <;> decide

theorem cash_iff (F : Family) (d : Block) (j : Index) :
    32 < payout F id d j ↔ favorable F d j := by
  by_cases high : ∃ i, 5 ≤ hits (F i) d
  · refine iff_of_true ?_ (Or.inl high)
    obtain ⟨i,hi⟩ := high
    apply lt_of_lt_of_le _ (ticket_le F id d j i)
    simp [prize,hi]
  by_cases fourj : hits (F j) d = 4
  · refine iff_of_true ?_ (Or.inr (Or.inr fourj))
    apply lt_of_lt_of_le _ (ticket_le F id d j j)
    simp [prize,fourj]
  let extra := if hits (F j) d = 3 then 10 else 5
  have splitPay : payout F id d j = (four F univ d).card * 10 + extra := by
    have term : ∀ i : Index, prize (hits (F i) d) (id i) j =
        (if hits (F i) d = 4 then 10 else 0) + (if i = j then extra else 0) := by
      intro i
      have no : ¬5 ≤ hits (F i) d := fun h => high ⟨i,h⟩
      by_cases hij : i=j
      · subst i
        simp [prize,no,fourj,extra]
      · simp [prize,no,hij]
    unfold payout four
    simp_rw [term]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← sum_filter,sum_const_nat (m:=10) (fun _ _ => rfl)]
  unfold favorable
  simp only [high,fourj,false_or,or_false]
  have h : extra=5 ∨ extra=10 := by unfold extra; split <;> omega
  omega

theorem profits_eq (F : Family) : profits F id = outcomes F := by
  unfold profits outcomes
  simp_rw [cash_iff]

theorem reindex (F : Family) (e : Index ≃ Index) :
    profits F e = outcomes (F ∘ e.symm) := by
  rw [← profits_eq]
  have eq : ∀ d j, payout F e d j = payout (F ∘ e.symm) id d j := by
    intro d j
    apply sum_equiv e (fun _ => by simp)
    intro i _
    simp
  unfold profits
  simp_rw [eq]

/-- No assumption of distinct blue choices. Repetition of red blocks is allowed. -/
theorem ordinary_maximum :
    (∀ F : Family, valid F → ∀ b : Index → Index, guarantee F b → profits F b ≤ 451392) ∧
    (valid v02 ∧ guarantee v02 id ∧ profits v02 id = 451392) := by
  constructor
  · intro F v b hb
    let e := Equiv.ofBijective b ((all_blue F v b).mp hb)
    change profits F e ≤ _
    rw [reindex]
    exact maximum.1 _ (fun i => v (e.symm i))
  · exact ⟨v02_valid,(all_blue v02 v02_valid id).mpr Function.bijective_id,
      (profits_eq v02).trans public_example.2⟩

#print axioms ordinary_maximum
#print axioms all_blue
#print axioms sample_size
end P001
