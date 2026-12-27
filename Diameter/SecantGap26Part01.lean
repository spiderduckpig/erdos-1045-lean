module

public import Diameter.Defs
public import Diameter.SecantBoxes26
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser26Data
import Diameter.MatrixLoser26Group1

/-!
# Absolute comparison target for the order-26 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order26

open SecantMatrix.Loser26 (gap)

noncomputable def target : ℝ := (GridTrial.target 26 : ℝ) + Real.log ((26 : ℝ)^26)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 26⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch0 : List.all [224, 112] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order26
