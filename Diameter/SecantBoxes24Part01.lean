module

public import Diameter.Defs
public import Diameter.SecantFamily24
public import Diameter.SecantFamilyReference
import Diameter.SecantGap22
import Diameter.BuildAfterMatrixRoot108Part0

/-!
# Exact geometric and scalar inputs for the order-24 exclusions
-/

@[expose] public section

namespace Erdos1045.Secant.Order24

open Price

def box (code : ℕ) (i : Fin 24) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 12) : QI :=
  Family.transverseBox 40 code i

def checkVertices (code : ℕ) : Bool :=
  Family.checkVertices (m := 12) family 40 code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 12 40).Away := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch0 : List.all [112, 232, 56, 184, 176, 96] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order24
