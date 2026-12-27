module

public import Diameter.Defs
public import Diameter.IntervalFourthInput
public import Diameter.IntervalFourthSum
import Diameter.BuildAfterPerimeterIntegral

@[expose] public section

namespace Erdos1045.Filters

open ChordFourth

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem Sample.fourth17_992 :
    (34:ℝ)^2 * Frozen.fourth
      (Tail.ratios (Tail.complete 34 (Box.field (word 17 992)))) ≤ 0.9^2 := by
  have hv : Valid 17 992 input34 := by decide +kernel
  have hc : Costs 34 input34 := by decide +kernel
  exact bound hv hc

theorem Sample.fourth20_4032 :
    (40:ℝ)^2 * Frozen.fourth
      (Tail.ratios (Tail.complete 40 (Box.field (word 20 4032)))) ≤ 0.9^2 := by
  have hv : Valid 20 4032 input40 := by decide +kernel
  have hc : Costs 40 input40 := by decide +kernel
  exact bound hv hc

end Erdos1045.Filters
