module

public import Diameter.StationarySamples96Part04

@[expose] public section

namespace Erdos1045.Stationary.Order96

open Grid

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom220 : Segment sampleCheck 220 225 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom225 : Segment sampleCheck 225 230 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom230 : Segment sampleCheck 230 235 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom235 : Segment sampleCheck 235 240 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom240 : Segment sampleCheck 240 245 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom245 : Segment sampleCheck 245 250 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom250 : Segment sampleCheck 250 255 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom255 : Segment sampleCheck 255 260 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom260 : Segment sampleCheck 260 265 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom265 : Segment sampleCheck 265 270 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom270 : Segment sampleCheck 270 275 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom275 : Segment sampleCheck 275 280 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom280 : Segment sampleCheck 280 285 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom285 : Segment sampleCheck 285 290 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom290 : Segment sampleCheck 290 291 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 96 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 66 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom5 checkedFrom10)) (Grid.Segment.join (Grid.Segment.join checkedFrom15 checkedFrom20) (Grid.Segment.join checkedFrom25 checkedFrom30))) (Grid.Segment.join (Grid.Segment.join checkedFrom35 (Grid.Segment.join checkedFrom40 checkedFrom45)) (Grid.Segment.join (Grid.Segment.join checkedFrom50 checkedFrom55) (Grid.Segment.join checkedFrom60 checkedFrom65)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom70 (Grid.Segment.join checkedFrom75 checkedFrom80)) (Grid.Segment.join (Grid.Segment.join checkedFrom85 checkedFrom90) (Grid.Segment.join checkedFrom95 checkedFrom100))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom105 checkedFrom110) (Grid.Segment.join checkedFrom115 checkedFrom120)) (Grid.Segment.join (Grid.Segment.join checkedFrom125 checkedFrom130) (Grid.Segment.join checkedFrom135 checkedFrom140))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom145 (Grid.Segment.join checkedFrom150 checkedFrom155)) (Grid.Segment.join (Grid.Segment.join checkedFrom160 checkedFrom165) (Grid.Segment.join checkedFrom170 checkedFrom175))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom180 checkedFrom185) (Grid.Segment.join checkedFrom190 checkedFrom195)) (Grid.Segment.join (Grid.Segment.join checkedFrom200 checkedFrom205) (Grid.Segment.join checkedFrom210 checkedFrom215)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom220 (Grid.Segment.join checkedFrom225 checkedFrom230)) (Grid.Segment.join (Grid.Segment.join checkedFrom235 checkedFrom240) (Grid.Segment.join checkedFrom245 checkedFrom250))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom255 checkedFrom260) (Grid.Segment.join checkedFrom265 checkedFrom270)) (Grid.Segment.join (Grid.Segment.join checkedFrom275 checkedFrom280) (Grid.Segment.join checkedFrom285 checkedFrom290))))))

end Erdos1045.Stationary.Order96
