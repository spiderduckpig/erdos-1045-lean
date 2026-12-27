module

public import Diameter.StationarySamples24Chunk01

@[expose] public section

namespace Erdos1045.Stationary.Order24

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom30 : Segment sampleCheck 30 40 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom40 : Segment sampleCheck 40 50 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom50 : Segment sampleCheck 50 60 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom60 : Segment sampleCheck 60 70 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom70 : Segment sampleCheck 70 75 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom10) (Grid.Segment.join checkedFrom20 checkedFrom30)) (Grid.Segment.join (Grid.Segment.join checkedFrom40 checkedFrom50) (Grid.Segment.join checkedFrom60 checkedFrom70)))

end Erdos1045.Stationary.Order24
