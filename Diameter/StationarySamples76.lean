module

public import Diameter.StationarySamples76Part03
import Diameter.BuildAfterSmallCert10R30Group1

@[expose] public section

namespace Erdos1045.Stationary.Order76

open Grid

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom155 : Segment sampleCheck 155 160 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom160 : Segment sampleCheck 160 165 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom165 : Segment sampleCheck 165 170 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom170 : Segment sampleCheck 170 175 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom175 : Segment sampleCheck 175 180 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom180 : Segment sampleCheck 180 185 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom185 : Segment sampleCheck 185 190 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom190 : Segment sampleCheck 190 195 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom195 : Segment sampleCheck 195 200 :=
  Segment.checked (by decide +kernel)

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
theorem checkedFrom230 : Segment sampleCheck 230 231 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 76 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom5) (Grid.Segment.join checkedFrom10 (Grid.Segment.join checkedFrom15 checkedFrom20))) (Grid.Segment.join (Grid.Segment.join checkedFrom25 (Grid.Segment.join checkedFrom30 checkedFrom35)) (Grid.Segment.join checkedFrom40 (Grid.Segment.join checkedFrom45 checkedFrom50)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom55 (Grid.Segment.join checkedFrom60 checkedFrom65)) (Grid.Segment.join checkedFrom70 (Grid.Segment.join checkedFrom75 checkedFrom80))) (Grid.Segment.join (Grid.Segment.join checkedFrom85 (Grid.Segment.join checkedFrom90 checkedFrom95)) (Grid.Segment.join checkedFrom100 (Grid.Segment.join checkedFrom105 checkedFrom110))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom115 (Grid.Segment.join checkedFrom120 checkedFrom125)) (Grid.Segment.join checkedFrom130 (Grid.Segment.join checkedFrom135 checkedFrom140))) (Grid.Segment.join (Grid.Segment.join checkedFrom145 (Grid.Segment.join checkedFrom150 checkedFrom155)) (Grid.Segment.join checkedFrom160 (Grid.Segment.join checkedFrom165 checkedFrom170)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom175 (Grid.Segment.join checkedFrom180 checkedFrom185)) (Grid.Segment.join checkedFrom190 (Grid.Segment.join checkedFrom195 checkedFrom200))) (Grid.Segment.join (Grid.Segment.join checkedFrom205 (Grid.Segment.join checkedFrom210 checkedFrom215)) (Grid.Segment.join checkedFrom220 (Grid.Segment.join checkedFrom225 checkedFrom230))))))

end Erdos1045.Stationary.Order76
