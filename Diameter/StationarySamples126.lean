module

public import Diameter.StationarySamples126Part02
import Diameter.BuildAfterMatrixRoot124Part1

@[expose] public section

namespace Erdos1045.Stationary.Order126

open Grid

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom320 : Segment sampleCheck 320 325 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom325 : Segment sampleCheck 325 330 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom330 : Segment sampleCheck 330 335 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom335 : Segment sampleCheck 335 340 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom340 : Segment sampleCheck 340 345 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom345 : Segment sampleCheck 345 350 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom350 : Segment sampleCheck 350 355 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom355 : Segment sampleCheck 355 360 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom360 : Segment sampleCheck 360 365 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom365 : Segment sampleCheck 365 370 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom370 : Segment sampleCheck 370 375 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom375 : Segment sampleCheck 375 380 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom380 : Segment sampleCheck 380 381 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 126 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 67 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom5) (Grid.Segment.join checkedFrom10 checkedFrom15)) (Grid.Segment.join (Grid.Segment.join checkedFrom20 checkedFrom25) (Grid.Segment.join checkedFrom30 (Grid.Segment.join checkedFrom35 checkedFrom40)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom45 checkedFrom50) (Grid.Segment.join checkedFrom55 (Grid.Segment.join checkedFrom60 checkedFrom65))) (Grid.Segment.join (Grid.Segment.join checkedFrom70 checkedFrom75) (Grid.Segment.join checkedFrom80 (Grid.Segment.join checkedFrom85 checkedFrom90))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom95 checkedFrom100) (Grid.Segment.join checkedFrom105 checkedFrom110)) (Grid.Segment.join (Grid.Segment.join checkedFrom115 checkedFrom120) (Grid.Segment.join checkedFrom125 (Grid.Segment.join checkedFrom130 checkedFrom135)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom140 checkedFrom145) (Grid.Segment.join checkedFrom150 (Grid.Segment.join checkedFrom155 checkedFrom160))) (Grid.Segment.join (Grid.Segment.join checkedFrom165 checkedFrom170) (Grid.Segment.join checkedFrom175 (Grid.Segment.join checkedFrom180 checkedFrom185)))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom190 checkedFrom195) (Grid.Segment.join checkedFrom200 checkedFrom205)) (Grid.Segment.join (Grid.Segment.join checkedFrom210 checkedFrom215) (Grid.Segment.join checkedFrom220 (Grid.Segment.join checkedFrom225 checkedFrom230)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom235 checkedFrom240) (Grid.Segment.join checkedFrom245 (Grid.Segment.join checkedFrom250 checkedFrom255))) (Grid.Segment.join (Grid.Segment.join checkedFrom260 checkedFrom265) (Grid.Segment.join checkedFrom270 (Grid.Segment.join checkedFrom275 checkedFrom280))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom285 checkedFrom290) (Grid.Segment.join checkedFrom295 (Grid.Segment.join checkedFrom300 checkedFrom305))) (Grid.Segment.join (Grid.Segment.join checkedFrom310 checkedFrom315) (Grid.Segment.join checkedFrom320 (Grid.Segment.join checkedFrom325 checkedFrom330)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom335 checkedFrom340) (Grid.Segment.join checkedFrom345 (Grid.Segment.join checkedFrom350 checkedFrom355))) (Grid.Segment.join (Grid.Segment.join checkedFrom360 checkedFrom365) (Grid.Segment.join checkedFrom370 (Grid.Segment.join checkedFrom375 checkedFrom380)))))))

end Erdos1045.Stationary.Order126
