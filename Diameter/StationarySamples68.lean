module

public import Diameter.StationarySamples68Part02

@[expose] public section

namespace Erdos1045.Stationary.Order68

open Grid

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
theorem checkedFrom186 : Segment sampleCheck 186 192 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom192 : Segment sampleCheck 192 198 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom198 : Segment sampleCheck 198 204 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom204 : Segment sampleCheck 204 207 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 68 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom6) (Grid.Segment.join checkedFrom12 checkedFrom18)) (Grid.Segment.join (Grid.Segment.join checkedFrom24 checkedFrom30) (Grid.Segment.join checkedFrom36 checkedFrom42))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom48 checkedFrom54) (Grid.Segment.join checkedFrom60 checkedFrom66)) (Grid.Segment.join (Grid.Segment.join checkedFrom72 checkedFrom78) (Grid.Segment.join checkedFrom84 (Grid.Segment.join checkedFrom90 checkedFrom96))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom102 checkedFrom108) (Grid.Segment.join checkedFrom114 checkedFrom120)) (Grid.Segment.join (Grid.Segment.join checkedFrom126 checkedFrom132) (Grid.Segment.join checkedFrom138 (Grid.Segment.join checkedFrom144 checkedFrom150)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom156 checkedFrom162) (Grid.Segment.join checkedFrom168 checkedFrom174)) (Grid.Segment.join (Grid.Segment.join checkedFrom180 checkedFrom186) (Grid.Segment.join checkedFrom192 (Grid.Segment.join checkedFrom198 checkedFrom204))))))

end Erdos1045.Stationary.Order68
