module

public import Diameter.StationarySamples52Part01
import Diameter.BuildAfterMatrixFrame100

@[expose] public section

namespace Erdos1045.Stationary.Order52

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom80 : Segment sampleCheck 80 88 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom88 : Segment sampleCheck 88 96 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom96 : Segment sampleCheck 96 104 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom104 : Segment sampleCheck 104 112 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom112 : Segment sampleCheck 112 120 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom120 : Segment sampleCheck 120 128 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom128 : Segment sampleCheck 128 136 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom136 : Segment sampleCheck 136 144 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom144 : Segment sampleCheck 144 152 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom152 : Segment sampleCheck 152 159 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 52 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 64 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom8) (Grid.Segment.join checkedFrom16 (Grid.Segment.join checkedFrom24 checkedFrom32))) (Grid.Segment.join (Grid.Segment.join checkedFrom40 checkedFrom48) (Grid.Segment.join checkedFrom56 (Grid.Segment.join checkedFrom64 checkedFrom72)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom80 checkedFrom88) (Grid.Segment.join checkedFrom96 (Grid.Segment.join checkedFrom104 checkedFrom112))) (Grid.Segment.join (Grid.Segment.join checkedFrom120 checkedFrom128) (Grid.Segment.join checkedFrom136 (Grid.Segment.join checkedFrom144 checkedFrom152)))))

end Erdos1045.Stationary.Order52
