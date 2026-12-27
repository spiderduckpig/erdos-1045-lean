module

public import Diameter.StationarySamples88Part04

@[expose] public section

namespace Erdos1045.Stationary.Order88

open Grid

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom200 : Segment sampleCheck 200 205 :=
  Segment.checked (by decide +kernel)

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
theorem checkedFrom265 : Segment sampleCheck 265 267 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 88 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 66 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom5 checkedFrom10)) (Grid.Segment.join checkedFrom15 (Grid.Segment.join checkedFrom20 checkedFrom25))) (Grid.Segment.join (Grid.Segment.join checkedFrom30 (Grid.Segment.join checkedFrom35 checkedFrom40)) (Grid.Segment.join (Grid.Segment.join checkedFrom45 checkedFrom50) (Grid.Segment.join checkedFrom55 checkedFrom60)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom65 (Grid.Segment.join checkedFrom70 checkedFrom75)) (Grid.Segment.join (Grid.Segment.join checkedFrom80 checkedFrom85) (Grid.Segment.join checkedFrom90 checkedFrom95))) (Grid.Segment.join (Grid.Segment.join checkedFrom100 (Grid.Segment.join checkedFrom105 checkedFrom110)) (Grid.Segment.join (Grid.Segment.join checkedFrom115 checkedFrom120) (Grid.Segment.join checkedFrom125 checkedFrom130))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom135 (Grid.Segment.join checkedFrom140 checkedFrom145)) (Grid.Segment.join checkedFrom150 (Grid.Segment.join checkedFrom155 checkedFrom160))) (Grid.Segment.join (Grid.Segment.join checkedFrom165 (Grid.Segment.join checkedFrom170 checkedFrom175)) (Grid.Segment.join (Grid.Segment.join checkedFrom180 checkedFrom185) (Grid.Segment.join checkedFrom190 checkedFrom195)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom200 (Grid.Segment.join checkedFrom205 checkedFrom210)) (Grid.Segment.join (Grid.Segment.join checkedFrom215 checkedFrom220) (Grid.Segment.join checkedFrom225 checkedFrom230))) (Grid.Segment.join (Grid.Segment.join checkedFrom235 (Grid.Segment.join checkedFrom240 checkedFrom245)) (Grid.Segment.join (Grid.Segment.join checkedFrom250 checkedFrom255) (Grid.Segment.join checkedFrom260 checkedFrom265))))))

end Erdos1045.Stationary.Order88
