module

public import Diameter.GraphQPackBudget
public import Diameter.SaturationPackVec

/-!
# Exact sparse vectors for smooth chord terms

A pair of angle labels contributes a difference of two coordinate vectors.
The linear and quadratic terms can be packed directly from those labels.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Frame

open SmoothBox

variable {d k : ℕ} (f : Frame d k)

def vTerm (c : List ℕ) (j l : ℕ) (q : ℚ) (a D : Box) : PForm d k :=
  if q = 0 then 0 else
    PForm.scale (Box.exactRat q / D)
      (PForm.scale (-a.sin) (PForm.vlin _ _ (f.unitVec_models l j)) +
       PForm.scale (curve (decide (0 ≤ q)) a (endpoint c j l q))
         (PForm.vsq _ _ (f.unitVec_models l j)))

@[simp] theorem vTerm_source (c : List ℕ) (j l : ℕ) (q : ℚ) (a D : Box) :
    (f.vTerm c j l q a D).source =
      (SmoothBox.term c j l q a D (fun i => f.row l i - f.row j i) : BForm d k) := by
  unfold vTerm SmoothBox.term
  split <;> rfl

def smoothVec (c : List ℕ) (i j : ℕ) (r : ℚ) : PForm d k :=
  let n := c.sum
  let e := SmoothBox.E c i j r
  let D := SmoothBox.dist n e f.t
  PForm.const (D.log / Box.exactRat 2) +
    PForm.total fun b : Fin n => PForm.total fun a : Fin b.val =>
      f.vTerm c a.val b.val (e a.val * e b.val) (f.t b.val - f.t a.val) D

@[simp] theorem smoothVec_source (c : List ℕ) (i j : ℕ) (r : ℚ) :
    (f.smoothVec c i j r).source = f.smoothForm c i j r := by
  simp only [smoothVec,smoothForm,SmoothBox.cost,totalRange,PForm.source_add,
    PForm.source_const,PForm.source_total,vTerm_source]

end Erdos1045.Sine.Frame
