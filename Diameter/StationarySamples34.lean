module

public import Diameter.StationarySamples34Part01
import Diameter.BuildAfterMatrixRoot52Gram

@[expose] public section

namespace Erdos1045.Stationary.Order34

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom48 : Segment sampleCheck 48 60 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom60 : Segment sampleCheck 60 72 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom72 : Segment sampleCheck 72 84 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom84 : Segment sampleCheck 84 96 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom96 : Segment sampleCheck 96 105 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom12) (Grid.Segment.join checkedFrom24 checkedFrom36)) (Grid.Segment.join (Grid.Segment.join checkedFrom48 checkedFrom60) (Grid.Segment.join checkedFrom72 (Grid.Segment.join checkedFrom84 checkedFrom96))))

end Erdos1045.Stationary.Order34
