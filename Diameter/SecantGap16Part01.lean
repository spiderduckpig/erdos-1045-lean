module

public import Diameter.Defs
public import Diameter.SecantExclusion16
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser16Data
import Diameter.MatrixRoot16Rows27

/-!
# Absolute comparison target for the order-sixteen exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open SecantMatrix.Loser16 (gap)

noncomputable def target : ℝ := (GridTrial.target 16 : ℝ) + Real.log ((16 : ℝ)^16)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 16⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch0 : List.all [12, 44, 20, 36, 42, 8] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order16
