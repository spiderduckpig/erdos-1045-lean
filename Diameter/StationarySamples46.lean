module

public import Diameter.StationarySamples46Part01
import Diameter.BuildAfterSmallCert10R20Data

@[expose] public section

namespace Erdos1045.Stationary.Order46

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom72 : Segment sampleCheck 72 81 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom81 : Segment sampleCheck 81 90 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom90 : Segment sampleCheck 90 99 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom99 : Segment sampleCheck 99 108 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom108 : Segment sampleCheck 108 117 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom117 : Segment sampleCheck 117 126 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom126 : Segment sampleCheck 126 135 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom135 : Segment sampleCheck 135 141 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_upper (by decide : 46 ≤ 126) separation_checked size_checked nearby rows_checked
    (Packed.triangle_symm _ jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom9) (Grid.Segment.join checkedFrom18 checkedFrom27)) (Grid.Segment.join (Grid.Segment.join checkedFrom36 checkedFrom45) (Grid.Segment.join checkedFrom54 checkedFrom63))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom72 checkedFrom81) (Grid.Segment.join checkedFrom90 checkedFrom99)) (Grid.Segment.join (Grid.Segment.join checkedFrom108 checkedFrom117) (Grid.Segment.join checkedFrom126 checkedFrom135))))

end Erdos1045.Stationary.Order46
