module

public import Diameter.Defs
public import Diameter.SecantBoxes20
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser20Data
import Diameter.MatrixLoser20Group9
import Diameter.BuildAfterStationarySamples104Mid

/-!
# Absolute comparison target for the order-20 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order20

open SecantMatrix.Loser20 (gap)

noncomputable def target : ℝ := (GridTrial.target 20 : ℝ) + Real.log ((20 : ℝ)^20)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 20⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch0 : List.all [48, 88, 24, 52, 100, 92] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order20
