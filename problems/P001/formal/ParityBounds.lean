import Std

/-!
Parity. Variant using parity of the number of incident edge/nonedge pairs.
Uses Std and kernel reduction only.
This file checks the finite numerical inequalities. See Bounds and
Optimum for their application to an arbitrary family.
-/
namespace Parity
def C (b : Nat) : Nat := b * (b-1) / 2

def pairLow (v h x : Nat) : Nat :=
  16 * (351 - C v) + 13 * (C x - h) + 4 * C (v-x)

theorem twoCovers : ∀ x : Fin 28,
    816 ≤ pairLow 27 12 x.val ∧ 684 ≤ pairLow 27 30 x.val ∧
    364 ≤ pairLow 27 84 x.val ∧ 728 ≤ pairLow 26 84 x.val := by
  decide +kernel

def cst (s : Nat) : Nat :=
  if s = 4 then 816 else if s = 7 then 684 else 364

def duplicate (s a : Nat) : Nat :=
  3912 + 216*a + (if a = 0 then 0 else 8) +
  C (6-a) * cst s + a*(6-a)*416 + C a * 1716

theorem duplicates : ∀ a : Fin 7,
    14292 ≤ duplicate 4 a.val ∧ 13056 ≤ duplicate 7 a.val ∧
    9372 ≤ duplicate 10 a.val ∧ 9372 ≤ duplicate 13 a.val ∧
    9372 ≤ duplicate 16 a.val := by
  decide +kernel

def other (k t : Nat) : Nat :=
  max (26*k) (max (50*min k t + k) (72*min k 3 + 3*k))

-- Twice the loss bound. Subtraction on Nat is truncated at zero.
def twice (s a w r : Nat) : Nat :=
  let n := 6-a
  let k := C n-r
  let g := a+w
  let q := s-1-g-r
  let j := 2 * (2*r*k / n)
  let m := other k (max (2*n-4) (n-1))
  let i := 26*k*g + 50*j + r*k + q*m
  let base := 648*a + (if a = 0 then 0 else 24) +
    n*(728*(a-w) + 416*w) + 416*C (a-w) +
    1716*(C a-C (a-w)) + 816*r +
    (if a = 6 ∧ w = 0 then 120 else 0)
  2*base + 13*(702*k-i)

def row (s goal a w r : Nat) : Prop :=
  w ≤ a → r ≤ C (6-a) → a+w+r < s →
    2*goal ≤ twice s a w r ∧
    (s = 7 → twice s a w r = 2*goal → a = 6 ∧ w = 0 ∧ r = 0)
instance (s goal a w r : Nat) : Decidable (row s goal a w r) := by
  unfold row
  infer_instance

set_option maxHeartbeats 100000000 in
theorem singles : ∀ a w : Fin 7, ∀ r : Fin 16,
    row 4 21936 a w r ∧ row 7 10272 a w r ∧
    row 10 10272 a w r ∧ row 13 9768 a w r ∧ row 16 7459 a w r := by
  decide +kernel

theorem finalTable :
    16 * (92064 - 7459) + 0 * (3*86848) < 3 * 451392 ∧
    13 * (92064 - 9372) + 1 * (3*86848) < 3 * 451392 ∧
    10 * (92064 - 9372) + 2 * (3*86848) < 3 * 451392 ∧
     7 * (92064 - 10272) + 3 * (3*86848) = 3 * 451392 ∧
     4 * (92064 - 14292) + 4 * (3*86848) < 3 * 451392 ∧
     7873 + 5 * 86848 < 451392 ∧
     6 * 92064 + 3 * (3*86848) < 3 * 451392 ∧
     16 * (35*325 + 21*26 + 7 + 3*(15*351 + 6*27 + 1)) = 451392 := by
  decide +kernel

#print axioms Parity.twoCovers
#print axioms Parity.duplicates
#print axioms Parity.singles
#print axioms Parity.finalTable
end Parity
