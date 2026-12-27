module

public import Diameter.GraphQ
public import Diameter.SaturationPackForm

/-!
# Packing the smooth chord terms
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

variable {n d k : ℕ}

namespace SmoothBox

def packTerm (c : List ℕ) (j l : ℕ) (q : ℚ) (a D : Box) (v : Fin d → Box) : PForm d k :=
  if q = 0 then 0 else
    PForm.scale (Box.exactRat q / D)
      (PForm.scale (-a.sin) (PForm.lin v) +
       PForm.scale (curve (decide (0 ≤ q)) a (endpoint c j l q)) (PForm.sq v))

@[simp] theorem packTerm_source (c : List ℕ) (j l : ℕ) (q : ℚ) (a D : Box) (v : Fin d → Box) :
    (packTerm c j l q a D v : PForm d k).source = (term c j l q a D v : BForm d k) := by
  unfold packTerm term
  split <;> rfl

def packCost (n : ℕ) (c : List ℕ) (e : ℕ → ℚ) (t : ℕ → Box)
    (v : ℕ → ℕ → Fin d → Box) : PForm d k :=
  let D := dist n e t
  PForm.const (D.log / Box.exactRat 2) +
    PForm.total fun l : Fin n => PForm.total fun j : Fin l.val =>
      packTerm c j.val l.val (e j.val * e l.val) (t l.val - t j.val) D (v j.val l.val)

@[simp] theorem packCost_source (n : ℕ) (c : List ℕ) (e : ℕ → ℚ) (t : ℕ → Box)
    (v : ℕ → ℕ → Fin d → Box) :
    (packCost n c e t v : PForm d k).source = (cost n c e t v : BForm d k) := by
  simp only [packCost,cost,totalRange,PForm.source_add,PForm.source_const,
    PForm.source_total,packTerm_source]

end SmoothBox

namespace Frame

variable (f : Frame d k)

def smoothPacked (c : List ℕ) (i j : ℕ) (r : ℚ) : PForm d k :=
  SmoothBox.packCost c.sum c (SmoothBox.E c i j r) f.t
    (fun j l a => f.row l a - f.row j a)

@[simp] theorem smoothPacked_source (c : List ℕ) (i j : ℕ) (r : ℚ) :
    (f.smoothPacked c i j r).source = f.smoothForm c i j r :=
  SmoothBox.packCost_source _ _ _ _ _

end Frame

end Erdos1045.Sine
