module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter76
public import Diameter.StationaryGrid76

@[expose] public section

namespace Erdos1045.Stationary.Order76

open Grid

def localRows : Rows 76 := fun i =>
  if i.val < 38 then
    if i.val < 19 then
      if i.val < 9 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 38]
          else
            if i.val < 3 then
              [2, 39]
            else
              [3, 40]
        else
          if i.val < 6 then
            if i.val < 5 then
              [4, 41]
            else
              [5, 42]
          else
            if i.val < 7 then
              [6, 43]
            else
              if i.val < 8 then
                [7, 44]
              else
                [8, 45]
      else
        if i.val < 14 then
          if i.val < 11 then
            if i.val < 10 then
              [9, 46]
            else
              [10, 47]
          else
            if i.val < 12 then
              [11, 48]
            else
              if i.val < 13 then
                [12, 49]
              else
                [13, 50, 51]
        else
          if i.val < 16 then
            if i.val < 15 then
              [14, 52]
            else
              [15, 53]
          else
            if i.val < 17 then
              [16, 54]
            else
              if i.val < 18 then
                [17, 55]
              else
                [18, 56]
    else
      if i.val < 28 then
        if i.val < 23 then
          if i.val < 21 then
            if i.val < 20 then
              [19, 57]
            else
              [20, 58]
          else
            if i.val < 22 then
              [21, 59]
            else
              [22, 60]
        else
          if i.val < 25 then
            if i.val < 24 then
              [23, 61]
            else
              [24, 62]
          else
            if i.val < 26 then
              [25]
            else
              if i.val < 27 then
                [26, 63]
              else
                [27, 64]
      else
        if i.val < 33 then
          if i.val < 30 then
            if i.val < 29 then
              [28, 65]
            else
              [29, 66]
          else
            if i.val < 31 then
              [30, 67]
            else
              if i.val < 32 then
                [31, 68]
              else
                [32, 69]
        else
          if i.val < 35 then
            if i.val < 34 then
              [33, 70]
            else
              [34, 71]
          else
            if i.val < 36 then
              [35, 72]
            else
              if i.val < 37 then
                [36, 73]
              else
                [37, 74]
  else
    if i.val < 57 then
      if i.val < 47 then
        if i.val < 42 then
          if i.val < 40 then
            if i.val < 39 then
              [0, 38, 75]
            else
              [1, 39]
          else
            if i.val < 41 then
              [2, 40]
            else
              [3, 41]
        else
          if i.val < 44 then
            if i.val < 43 then
              [4, 42]
            else
              [5, 43]
          else
            if i.val < 45 then
              [6, 44]
            else
              if i.val < 46 then
                [7, 45]
              else
                [8, 46]
      else
        if i.val < 52 then
          if i.val < 49 then
            if i.val < 48 then
              [9, 47]
            else
              [10, 48]
          else
            if i.val < 50 then
              [11, 49]
            else
              if i.val < 51 then
                [12, 50]
              else
                [13]
        else
          if i.val < 54 then
            if i.val < 53 then
              [14, 51]
            else
              [15, 52]
          else
            if i.val < 55 then
              [16, 53]
            else
              if i.val < 56 then
                [17, 54]
              else
                [18, 55]
    else
      if i.val < 66 then
        if i.val < 61 then
          if i.val < 59 then
            if i.val < 58 then
              [19, 56]
            else
              [20, 57]
          else
            if i.val < 60 then
              [21, 58]
            else
              [22, 59]
        else
          if i.val < 63 then
            if i.val < 62 then
              [23, 60]
            else
              [24, 61]
          else
            if i.val < 64 then
              [25, 62, 63]
            else
              if i.val < 65 then
                [26, 64]
              else
                [27, 65]
      else
        if i.val < 71 then
          if i.val < 68 then
            if i.val < 67 then
              [28, 66]
            else
              [29, 67]
          else
            if i.val < 69 then
              [30, 68]
            else
              if i.val < 70 then
                [31, 69]
              else
                [32, 70]
        else
          if i.val < 73 then
            if i.val < 72 then
              [33, 71]
            else
              [34, 72]
          else
            if i.val < 74 then
              [35, 73]
            else
              if i.val < 75 then
                [36, 74]
              else
                [37, 75]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 76) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom0 : Segment sampleCheck 0 5 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom5 : Segment sampleCheck 5 10 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom10 : Segment sampleCheck 10 15 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom15 : Segment sampleCheck 15 20 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom20 : Segment sampleCheck 20 25 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom25 : Segment sampleCheck 25 30 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom30 : Segment sampleCheck 30 35 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom35 : Segment sampleCheck 35 40 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom40 : Segment sampleCheck 40 45 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom45 : Segment sampleCheck 45 50 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom50 : Segment sampleCheck 50 55 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom55 : Segment sampleCheck 55 60 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom60 : Segment sampleCheck 60 65 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom65 : Segment sampleCheck 65 70 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom70 : Segment sampleCheck 70 75 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom75 : Segment sampleCheck 75 80 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom80 : Segment sampleCheck 80 85 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom85 : Segment sampleCheck 85 90 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom90 : Segment sampleCheck 90 95 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom95 : Segment sampleCheck 95 100 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom100 : Segment sampleCheck 100 105 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom105 : Segment sampleCheck 105 110 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom110 : Segment sampleCheck 110 115 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom115 : Segment sampleCheck 115 120 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom120 : Segment sampleCheck 120 125 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom125 : Segment sampleCheck 125 130 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom130 : Segment sampleCheck 130 135 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom135 : Segment sampleCheck 135 140 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom140 : Segment sampleCheck 140 145 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom145 : Segment sampleCheck 145 150 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom150 : Segment sampleCheck 150 155 :=
  Segment.checked (by decide +kernel)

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
