import Scoring
import ParityBounds
open Finset
namespace P001
abbrev Rows := Finset Index
def valid (F : Family) := ∀ i, (F i).card = 6
def mult (F : Family) (S : Rows) (B : Block) := (S.filter fun j => F j = B).card
def distRows (F : Family) (S : Rows) (B P : Block) := S.filter fun j => B \ F j = P
def deg (F : Family) (S : Rows) (B : Block) (x : Point) := (distRows F S B {x}).card
def pos (F : Family) (S : Rows) (B : Block) := B.filter fun x => 0 < deg F S B x
def many (F : Family) (S : Rows) (B : Block) := B.filter fun x => 2 ≤ deg F S B x
def zeros (F : Family) (S : Rows) (B : Block) := B \ pos F S B
def edges (F : Family) (S : Rows) (B : Block) :=
  (powersetCard 2 (zeros F S B)).filter fun P => 0 < (distRows F S B P).card
def holes (F : Family) (S : Rows) (B : Block) :=
  powersetCard 2 (zeros F S B) \ edges F S B
def outside (B : Block) := (univ : Block) \ B
def extPairs (B : Block) := powersetCard 2 (outside B)
def overlap (F : Family) (S : Rows) (i : Index) (P : Block) :=
  ∑ Q ∈ extPairs (F i), ((S.erase i).filter fun j => 4 ≤ hits (F j) ((F i \ P) ∪ Q)).card
-- Loss for one four-hit index. This is an integer lower bound on its share.
def fourLoss (z y : ℕ) : ℕ := if z > 0 then 16 else if y ≤ 2 then 13 else if y = 3 then 0 else 4
def lo4 (F : Family) (S : Rows) (d : Block) : ℕ :=
  fourLoss (high F S d).card (four F S d).card
def pairLoss (F : Family) (S : Rows) (B P : Block) : ℕ :=
  ∑ Q ∈ extPairs B, lo4 F S ((B \ P) ∪ Q)
def hiLoss (z : ℕ) := if z ≥ 7 then 288 else if z ≥ 3 then 224 else if z ≥ 2 then 168 else 0
def highLoss (F : Family) (S : Rows) (B : Block) : ℕ :=
  ∑ d ∈ draws with 5 ≤ hits B d, hiLoss (high F S d).card
def rowLoss (F : Family) (S : Rows) (B : Block) : ℕ :=
  highLoss F S B + 7 * ∑ P ∈ powersetCard 2 B, pairLoss F S B P
end P001
