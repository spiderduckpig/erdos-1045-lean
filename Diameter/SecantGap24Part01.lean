module

public import Diameter.Defs
public import Diameter.SecantBoxes24
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser24Data
import Diameter.MatrixLoser24Group2
import Diameter.BuildAfterFourierReplay18

/-!
# Absolute comparison target for the order-24 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order24

open SecantMatrix.Loser24 (gap)

noncomputable def target : ℝ := (GridTrial.target 24 : ℝ) + Real.log ((24 : ℝ)^24)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 24⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch0 : List.all [112, 232, 56, 184, 176, 96] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order24
