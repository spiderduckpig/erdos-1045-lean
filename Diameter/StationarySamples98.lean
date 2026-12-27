module

public import Diameter.StationarySamples98Part04

@[expose] public section

namespace Erdos1045.Stationary.Order98

open Grid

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
theorem checkedFrom290 : Segment sampleCheck 290 295 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom295 : Segment sampleCheck 295 297 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 98 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 66 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom5 checkedFrom10)) (Grid.Segment.join (Grid.Segment.join checkedFrom15 checkedFrom20) (Grid.Segment.join checkedFrom25 checkedFrom30))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom35 checkedFrom40) (Grid.Segment.join checkedFrom45 checkedFrom50)) (Grid.Segment.join (Grid.Segment.join checkedFrom55 checkedFrom60) (Grid.Segment.join checkedFrom65 checkedFrom70)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom75 (Grid.Segment.join checkedFrom80 checkedFrom85)) (Grid.Segment.join (Grid.Segment.join checkedFrom90 checkedFrom95) (Grid.Segment.join checkedFrom100 checkedFrom105))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom110 checkedFrom115) (Grid.Segment.join checkedFrom120 checkedFrom125)) (Grid.Segment.join (Grid.Segment.join checkedFrom130 checkedFrom135) (Grid.Segment.join checkedFrom140 checkedFrom145))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom150 (Grid.Segment.join checkedFrom155 checkedFrom160)) (Grid.Segment.join (Grid.Segment.join checkedFrom165 checkedFrom170) (Grid.Segment.join checkedFrom175 checkedFrom180))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom185 checkedFrom190) (Grid.Segment.join checkedFrom195 checkedFrom200)) (Grid.Segment.join (Grid.Segment.join checkedFrom205 checkedFrom210) (Grid.Segment.join checkedFrom215 checkedFrom220)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom225 (Grid.Segment.join checkedFrom230 checkedFrom235)) (Grid.Segment.join (Grid.Segment.join checkedFrom240 checkedFrom245) (Grid.Segment.join checkedFrom250 checkedFrom255))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom260 checkedFrom265) (Grid.Segment.join checkedFrom270 checkedFrom275)) (Grid.Segment.join (Grid.Segment.join checkedFrom280 checkedFrom285) (Grid.Segment.join checkedFrom290 checkedFrom295))))))

end Erdos1045.Stationary.Order98
