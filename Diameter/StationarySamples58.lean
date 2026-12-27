module

public import Diameter.StationarySamples58Part01
import Diameter.BuildAfterMatrixFrame110

@[expose] public section

namespace Erdos1045.Stationary.Order58

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom91 : Segment sampleCheck 91 98 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom98 : Segment sampleCheck 98 105 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom105 : Segment sampleCheck 105 112 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom112 : Segment sampleCheck 112 119 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom119 : Segment sampleCheck 119 126 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom126 : Segment sampleCheck 126 133 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom133 : Segment sampleCheck 133 140 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom140 : Segment sampleCheck 140 147 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom147 : Segment sampleCheck 147 154 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom154 : Segment sampleCheck 154 161 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom161 : Segment sampleCheck 161 168 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom168 : Segment sampleCheck 168 175 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom175 : Segment sampleCheck 175 177 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 58 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom7 checkedFrom14)) (Grid.Segment.join checkedFrom21 (Grid.Segment.join checkedFrom28 checkedFrom35))) (Grid.Segment.join (Grid.Segment.join checkedFrom42 (Grid.Segment.join checkedFrom49 checkedFrom56)) (Grid.Segment.join (Grid.Segment.join checkedFrom63 checkedFrom70) (Grid.Segment.join checkedFrom77 checkedFrom84)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom91 (Grid.Segment.join checkedFrom98 checkedFrom105)) (Grid.Segment.join checkedFrom112 (Grid.Segment.join checkedFrom119 checkedFrom126))) (Grid.Segment.join (Grid.Segment.join checkedFrom133 (Grid.Segment.join checkedFrom140 checkedFrom147)) (Grid.Segment.join (Grid.Segment.join checkedFrom154 checkedFrom161) (Grid.Segment.join checkedFrom168 checkedFrom175)))))

end Erdos1045.Stationary.Order58
