module

public import Diameter.SaturationSineArcTest
public import Diameter.SaturationSineParts
public import Mathlib.Data.List.ProdSigma

@[expose] public section

namespace Erdos1045.Sine

open Finset

/-- Slot keys for a single skipped-gap loss, and the positive integral
coefficients of the half-spans making up its fourth angle. -/
structure ArcPiece where
  X : List ℕ
  Y : List ℕ
  G : List ℕ
  H : List (List ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Sort lifted slot labels after reducing them to the input half turn. -/
def slotKey (n : ℕ) (K : Finset ℕ) : List ℕ :=
  (List.range n).filter fun k => decide (k ∈ K.image (· % n))

def arcKey (n : ℕ) (l : List ℕ) (a b : ℕ) : List ℕ :=
  slotKey n ((Ico a b).image (slot l))

def gapKey (n : ℕ) (l : List ℕ) (j : ℕ) : List ℕ :=
  slotKey n (Ico (slot l (j-1)+1) (slot l j))

def missingCuts (l : List ℕ) : Finset ℕ :=
  (Ioo 0 l.length).filter fun j => slot l (j-1)+1 < slot l j

def GapOrder (l order : List ℕ) : Bool :=
  decide (order.Nodup ∧ order.toFinset = missingCuts l)

/-- The parts in increasing order. -/
def partList (A : Finset ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  ((List.range b).product (List.range (b+1))).filter fun r => decide (r ∈ parts A a b)

def earlier (A : Finset ℕ) (a b : ℕ) : List ℕ :=
  (List.range b).filter fun k => decide (k ∈ A ∧ a < k)

def arcPiece (n : ℕ) (l : List ℕ) (A : Finset ℕ) (j : ℕ) (r s : ℕ × ℕ) : ArcPiece :=
  let X := arcKey n l r.1 r.2
  let Y := arcKey n l s.1 s.2
  let G := gapKey n l j
  let M := if r.2 < s.1 then [(arcKey n l r.2 s.1, 2)] else []
  let E := (earlier A r.1 s.2).map
    fun k => (gapKey n l k, 2)
  ⟨X,Y,G,[(X,1),(Y,1),(G,1)] ++ M ++ E⟩

def piecesAt (n : ℕ) (l : List ℕ) (A : Finset ℕ) (j : ℕ) : List ArcPiece :=
  (partList A 0 j).flatMap fun r =>
    (partList A j l.length).map fun s => arcPiece n l A j r s

def piecesFrom (n : ℕ) (l : List ℕ) : Finset ℕ → List ℕ → List ArcPiece
  | _, [] => []
  | A, j::js => piecesAt n l A j ++ piecesFrom n l (insert j A) js

/-- All cross losses in the requested order of insertions. -/
def Pieces (n : ℕ) (l order : List ℕ) : List ArcPiece := piecesFrom n l ∅ order

noncomputable section

def ArcPiece.angle (x : ArcPiece) (S : List ℕ → ℝ) : ℝ :=
  (x.H.map fun t => (t.2 : ℝ) * S t.1).sum

def ArcPiece.value (x : ArcPiece) (S : List ℕ → ℝ) (K : List ℕ) : ℝ :=
  loss (S x.X) (S x.Y) (S x.G) (x.angle S) (S K)

end

end Erdos1045.Sine
