module

public import Diameter.Defs
public import Diameter.SecantBoxes
public import Diameter.SecantLosing16
public import Diameter.FiltersWord
import Diameter.SecantGap14

/-!
# Certified rational vertex boxes for the eleven exclusion references
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Price ReferenceBoxes

def box (code : ℕ) (i : Fin 16) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 8) : QI :=
  (transversePart (Filters.word 8 code) 40 i).round (10^22)

def checkVertices (code : ℕ) : Bool :=
  (List.finRange 16).all fun i ↦
    withinVertex scale (Z code i) (vertex (Filters.word 8 code) 40 i)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 8 40).Away := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem boxBatch0 : List.all [12, 44, 20, 36, 42, 8] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order16
