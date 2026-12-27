module

public import Diameter.StationarySamples62Part01

@[expose] public section

namespace Erdos1045.Stationary.Order62

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom96 : Segment sampleCheck 96 102 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom102 : Segment sampleCheck 102 108 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom108 : Segment sampleCheck 108 114 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom114 : Segment sampleCheck 114 120 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom120 : Segment sampleCheck 120 126 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom126 : Segment sampleCheck 126 132 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom132 : Segment sampleCheck 132 138 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom138 : Segment sampleCheck 138 144 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom144 : Segment sampleCheck 144 150 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom150 : Segment sampleCheck 150 156 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom156 : Segment sampleCheck 156 162 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom162 : Segment sampleCheck 162 168 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom168 : Segment sampleCheck 168 174 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom174 : Segment sampleCheck 174 180 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom180 : Segment sampleCheck 180 186 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom186 : Segment sampleCheck 186 189 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 62 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom6) (Grid.Segment.join checkedFrom12 checkedFrom18)) (Grid.Segment.join (Grid.Segment.join checkedFrom24 checkedFrom30) (Grid.Segment.join checkedFrom36 checkedFrom42))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom48 checkedFrom54) (Grid.Segment.join checkedFrom60 checkedFrom66)) (Grid.Segment.join (Grid.Segment.join checkedFrom72 checkedFrom78) (Grid.Segment.join checkedFrom84 checkedFrom90)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom96 checkedFrom102) (Grid.Segment.join checkedFrom108 checkedFrom114)) (Grid.Segment.join (Grid.Segment.join checkedFrom120 checkedFrom126) (Grid.Segment.join checkedFrom132 checkedFrom138))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom144 checkedFrom150) (Grid.Segment.join checkedFrom156 checkedFrom162)) (Grid.Segment.join (Grid.Segment.join checkedFrom168 checkedFrom174) (Grid.Segment.join checkedFrom180 checkedFrom186)))))

end Erdos1045.Stationary.Order62
