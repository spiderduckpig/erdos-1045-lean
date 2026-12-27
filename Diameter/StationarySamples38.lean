module

public import Diameter.StationarySamples38Part01

@[expose] public section

namespace Erdos1045.Stationary.Order38

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom55 : Segment sampleCheck 55 66 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom66 : Segment sampleCheck 66 77 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom77 : Segment sampleCheck 77 88 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom88 : Segment sampleCheck 88 99 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom99 : Segment sampleCheck 99 110 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom110 : Segment sampleCheck 110 117 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom11) (Grid.Segment.join checkedFrom22 (Grid.Segment.join checkedFrom33 checkedFrom44))) (Grid.Segment.join (Grid.Segment.join checkedFrom55 (Grid.Segment.join checkedFrom66 checkedFrom77)) (Grid.Segment.join checkedFrom88 (Grid.Segment.join checkedFrom99 checkedFrom110))))

end Erdos1045.Stationary.Order38
