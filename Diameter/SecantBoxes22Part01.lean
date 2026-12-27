module

public import Diameter.Defs
public import Diameter.SecantFamily22
public import Diameter.SecantFamilyReference
import Diameter.SecantGap20
import Diameter.BuildAfterMatrixRoot100Part1

/-!
# Exact geometric and scalar inputs for the order-22 exclusions
-/

@[expose] public section

namespace Erdos1045.Secant.Order22

open Price

def box (code : ℕ) (i : Fin 22) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 11) : QI :=
  Family.transverseBox 40 code i

def checkVertices (code : ℕ) : Bool :=
  Family.checkVertices (m := 11) family 40 code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 11 40).Away := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch0 : List.all [56, 184, 104, 216, 48, 88] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order22
