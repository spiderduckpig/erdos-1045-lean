module

public import Diameter.StationarySamples44Part01
import Diameter.BuildAfterSmallCert10R19Group2

@[expose] public section

namespace Erdos1045.Stationary.Order44

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom63 : Segment sampleCheck 63 72 :=
  Segment.checked (by decide +kernel)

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

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom9 checkedFrom18)) (Grid.Segment.join (Grid.Segment.join checkedFrom27 checkedFrom36) (Grid.Segment.join checkedFrom45 checkedFrom54))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom63 checkedFrom72) (Grid.Segment.join checkedFrom81 checkedFrom90)) (Grid.Segment.join (Grid.Segment.join checkedFrom99 checkedFrom108) (Grid.Segment.join checkedFrom117 checkedFrom126))))

end Erdos1045.Stationary.Order44
