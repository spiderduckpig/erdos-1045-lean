module

public import Diameter.StationarySamples60Part01

@[expose] public section

namespace Erdos1045.Stationary.Order60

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
theorem checkedFrom175 : Segment sampleCheck 175 182 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom182 : Segment sampleCheck 182 183 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 60 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom7 checkedFrom14)) (Grid.Segment.join checkedFrom21 (Grid.Segment.join checkedFrom28 checkedFrom35))) (Grid.Segment.join (Grid.Segment.join checkedFrom42 (Grid.Segment.join checkedFrom49 checkedFrom56)) (Grid.Segment.join (Grid.Segment.join checkedFrom63 checkedFrom70) (Grid.Segment.join checkedFrom77 checkedFrom84)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom91 (Grid.Segment.join checkedFrom98 checkedFrom105)) (Grid.Segment.join (Grid.Segment.join checkedFrom112 checkedFrom119) (Grid.Segment.join checkedFrom126 checkedFrom133))) (Grid.Segment.join (Grid.Segment.join checkedFrom140 (Grid.Segment.join checkedFrom147 checkedFrom154)) (Grid.Segment.join (Grid.Segment.join checkedFrom161 checkedFrom168) (Grid.Segment.join checkedFrom175 checkedFrom182)))))

end Erdos1045.Stationary.Order60
