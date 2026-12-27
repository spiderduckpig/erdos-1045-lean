module

public import Diameter.StationarySamples32Part01
import Diameter.BuildAfterSecantLosing12

@[expose] public section

namespace Erdos1045.Stationary.Order32

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom52 : Segment sampleCheck 52 65 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom65 : Segment sampleCheck 65 78 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom78 : Segment sampleCheck 78 91 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom91 : Segment sampleCheck 91 99 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom13) (Grid.Segment.join checkedFrom26 checkedFrom39)) (Grid.Segment.join (Grid.Segment.join checkedFrom52 checkedFrom65) (Grid.Segment.join checkedFrom78 checkedFrom91)))

end Erdos1045.Stationary.Order32
