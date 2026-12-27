module

public import Diameter.StationarySamples70Part02
import Diameter.BuildGroup0186

@[expose] public section

namespace Erdos1045.Stationary.Order70

open Grid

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
theorem checkedFrom204 : Segment sampleCheck 204 210 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom210 : Segment sampleCheck 210 213 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 70 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom6) (Grid.Segment.join checkedFrom12 checkedFrom18)) (Grid.Segment.join (Grid.Segment.join checkedFrom24 checkedFrom30) (Grid.Segment.join checkedFrom36 (Grid.Segment.join checkedFrom42 checkedFrom48)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom54 checkedFrom60) (Grid.Segment.join checkedFrom66 checkedFrom72)) (Grid.Segment.join (Grid.Segment.join checkedFrom78 checkedFrom84) (Grid.Segment.join checkedFrom90 (Grid.Segment.join checkedFrom96 checkedFrom102))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom108 checkedFrom114) (Grid.Segment.join checkedFrom120 checkedFrom126)) (Grid.Segment.join (Grid.Segment.join checkedFrom132 checkedFrom138) (Grid.Segment.join checkedFrom144 (Grid.Segment.join checkedFrom150 checkedFrom156)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom162 checkedFrom168) (Grid.Segment.join checkedFrom174 checkedFrom180)) (Grid.Segment.join (Grid.Segment.join checkedFrom186 checkedFrom192) (Grid.Segment.join checkedFrom198 (Grid.Segment.join checkedFrom204 checkedFrom210))))))

end Erdos1045.Stationary.Order70
