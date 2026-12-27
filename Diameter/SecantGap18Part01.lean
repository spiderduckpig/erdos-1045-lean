module

public import Diameter.Defs
public import Diameter.SecantBoxes18
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser18Data
import Diameter.MatrixLoser18Group7

/-!
# Absolute comparison target for the order-18 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order18

open SecantMatrix.Loser18 (gap)

noncomputable def target : ℝ := (GridTrial.target 18 : ℝ) + Real.log ((18 : ℝ)^18)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 18⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch0 : List.all [24, 52, 44, 76, 40, 12] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order18
