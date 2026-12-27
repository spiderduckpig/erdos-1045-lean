module

public import Diameter.Defs
public import Diameter.SecantBoxes22
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser22Data
import Diameter.MatrixLoser22Group4
import Diameter.BuildAfterStationarySamples112MidPart03

/-!
# Absolute comparison target for the order-22 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order22

open SecantMatrix.Loser22 (gap)

noncomputable def target : ℝ := (GridTrial.target 22 : ℝ) + Real.log ((22 : ℝ)^22)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 22⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch0 : List.all [56, 184, 104, 216, 48, 88] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order22
