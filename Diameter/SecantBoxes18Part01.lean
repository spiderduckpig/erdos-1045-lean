module

public import Diameter.Defs
public import Diameter.SecantFamily18
public import Diameter.SecantFamilyReference
import Diameter.SecantGap16
import Diameter.BuildAfterMatrixRoot84Part1

/-!
# Exact geometric and scalar inputs for the order-18 exclusions
-/

@[expose] public section

namespace Erdos1045.Secant.Order18

open Price

def box (code : ℕ) (i : Fin 18) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 9) : QI :=
  Family.transverseBox 40 code i

def checkVertices (code : ℕ) : Bool :=
  Family.checkVertices (m := 9) family 40 code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 9 40).Away := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch0 : List.all [24, 52, 44, 76, 40, 12] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order18
