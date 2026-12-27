module

public import Diameter.Defs
public import Diameter.SecantFamily32
public import Diameter.SecantFamilyReference
import Diameter.SecantGap30
import Diameter.BuildAfterStationarySamples126Part02

/-!
# Exact geometric and scalar inputs for the order-32 exclusions
-/

@[expose] public section

namespace Erdos1045.Secant.Order32

open Price

def box (code : ℕ) (i : Fin 32) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 16) : QI :=
  Family.transverseBox 40 code i

def checkVertices (code : ℕ) : Bool :=
  Family.checkVertices (m := 16) family 40 code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 16 40).Away := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch0 : List.all [960] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order32
