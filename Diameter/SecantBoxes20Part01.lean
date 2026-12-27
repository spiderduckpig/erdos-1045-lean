module

public import Diameter.Defs
public import Diameter.SecantFamily20
public import Diameter.SecantFamilyReference
import Diameter.SecantGap18
import Diameter.BuildAfterMatrixRoot90Part0

/-!
# Exact geometric and scalar inputs for the order-20 exclusions
-/

@[expose] public section

namespace Erdos1045.Secant.Order20

open Price

def box (code : ℕ) (i : Fin 20) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 10) : QI :=
  Family.transverseBox 40 code i

def checkVertices (code : ℕ) : Bool :=
  Family.checkVertices (m := 10) family 40 code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 10 40).Away := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch0 : List.all [48, 88, 24, 52, 100, 92] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order20
