module

public import Diameter.StationarySamples90Part04

@[expose] public section

namespace Erdos1045.Stationary.Order90

open Grid

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom205 : Segment sampleCheck 205 210 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom210 : Segment sampleCheck 210 215 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom215 : Segment sampleCheck 215 220 :=
  Segment.checked (by decide +kernel)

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
theorem checkedFrom270 : Segment sampleCheck 270 273 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 90 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 66 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom5 checkedFrom10)) (Grid.Segment.join checkedFrom15 (Grid.Segment.join checkedFrom20 checkedFrom25))) (Grid.Segment.join (Grid.Segment.join checkedFrom30 (Grid.Segment.join checkedFrom35 checkedFrom40)) (Grid.Segment.join (Grid.Segment.join checkedFrom45 checkedFrom50) (Grid.Segment.join checkedFrom55 checkedFrom60)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom65 (Grid.Segment.join checkedFrom70 checkedFrom75)) (Grid.Segment.join (Grid.Segment.join checkedFrom80 checkedFrom85) (Grid.Segment.join checkedFrom90 checkedFrom95))) (Grid.Segment.join (Grid.Segment.join checkedFrom100 (Grid.Segment.join checkedFrom105 checkedFrom110)) (Grid.Segment.join (Grid.Segment.join checkedFrom115 checkedFrom120) (Grid.Segment.join checkedFrom125 checkedFrom130))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom135 (Grid.Segment.join checkedFrom140 checkedFrom145)) (Grid.Segment.join (Grid.Segment.join checkedFrom150 checkedFrom155) (Grid.Segment.join checkedFrom160 checkedFrom165))) (Grid.Segment.join (Grid.Segment.join checkedFrom170 (Grid.Segment.join checkedFrom175 checkedFrom180)) (Grid.Segment.join (Grid.Segment.join checkedFrom185 checkedFrom190) (Grid.Segment.join checkedFrom195 checkedFrom200)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom205 (Grid.Segment.join checkedFrom210 checkedFrom215)) (Grid.Segment.join (Grid.Segment.join checkedFrom220 checkedFrom225) (Grid.Segment.join checkedFrom230 checkedFrom235))) (Grid.Segment.join (Grid.Segment.join checkedFrom240 (Grid.Segment.join checkedFrom245 checkedFrom250)) (Grid.Segment.join (Grid.Segment.join checkedFrom255 checkedFrom260) (Grid.Segment.join checkedFrom265 checkedFrom270))))))

end Erdos1045.Stationary.Order90
