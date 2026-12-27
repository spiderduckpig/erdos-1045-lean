module

public import Diameter.Defs
public import Diameter.SecantBoxes30
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser30Data
import Diameter.MatrixLoser30Group0
import Diameter.BuildAfterSecantClose122

/-!
# Absolute comparison target for the order-30 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order30

open SecantMatrix.Loser30 (gap)

noncomputable def target : ℝ := (GridTrial.target 30 : ℝ) + Real.log ((30 : ℝ)^30)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 30⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch0 : List.all [480] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order30
