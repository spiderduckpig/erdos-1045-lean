module

public import Diameter.StationarySamples48Part01
import Diameter.BuildGroup0293

@[expose] public section

namespace Erdos1045.Stationary.Order48

open Grid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom72 : Segment sampleCheck 72 80 :=
  Segment.checked (by decide +kernel)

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
theorem checkedFrom144 : Segment sampleCheck 144 147 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 48 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 64 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom8) (Grid.Segment.join checkedFrom16 checkedFrom24)) (Grid.Segment.join (Grid.Segment.join checkedFrom32 checkedFrom40) (Grid.Segment.join checkedFrom48 (Grid.Segment.join checkedFrom56 checkedFrom64)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom72 checkedFrom80) (Grid.Segment.join checkedFrom88 (Grid.Segment.join checkedFrom96 checkedFrom104))) (Grid.Segment.join (Grid.Segment.join checkedFrom112 checkedFrom120) (Grid.Segment.join checkedFrom128 (Grid.Segment.join checkedFrom136 checkedFrom144)))))

end Erdos1045.Stationary.Order48
