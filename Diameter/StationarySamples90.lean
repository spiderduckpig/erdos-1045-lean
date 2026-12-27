module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter90
public import Diameter.StationaryGrid90

@[expose] public section

namespace Erdos1045.Stationary.Order90

open Grid

def localRows : Rows 90 := fun i =>
  if i.val < 45 then
    if i.val < 22 then
      if i.val < 11 then
        if i.val < 5 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 45]
          else
            if i.val < 3 then
              [2, 46]
            else
              if i.val < 4 then
                [3, 47]
              else
                [4, 48]
        else
          if i.val < 8 then
            if i.val < 6 then
              [5, 49]
            else
              if i.val < 7 then
                [6, 50]
              else
                [7, 51]
          else
            if i.val < 9 then
              [8, 52]
            else
              if i.val < 10 then
                [9, 53]
              else
                [10, 54]
      else
        if i.val < 16 then
          if i.val < 13 then
            if i.val < 12 then
              [11, 55]
            else
              [12, 56]
          else
            if i.val < 14 then
              [13, 57]
            else
              if i.val < 15 then
                [14, 58]
              else
                [15, 59, 60]
        else
          if i.val < 19 then
            if i.val < 17 then
              [16, 61]
            else
              if i.val < 18 then
                [17, 62]
              else
                [18, 63]
          else
            if i.val < 20 then
              [19, 64]
            else
              if i.val < 21 then
                [20, 65]
              else
                [21, 66]
    else
      if i.val < 33 then
        if i.val < 27 then
          if i.val < 24 then
            if i.val < 23 then
              [22, 67]
            else
              [23, 68]
          else
            if i.val < 25 then
              [24, 69]
            else
              if i.val < 26 then
                [25, 70]
              else
                [26, 71]
        else
          if i.val < 30 then
            if i.val < 28 then
              [27, 72]
            else
              if i.val < 29 then
                [28, 73]
              else
                [29, 74]
          else
            if i.val < 31 then
              [30]
            else
              if i.val < 32 then
                [31, 75]
              else
                [32, 76]
      else
        if i.val < 39 then
          if i.val < 36 then
            if i.val < 34 then
              [33, 77]
            else
              if i.val < 35 then
                [34, 78]
              else
                [35, 79]
          else
            if i.val < 37 then
              [36, 80]
            else
              if i.val < 38 then
                [37, 81]
              else
                [38, 82]
        else
          if i.val < 42 then
            if i.val < 40 then
              [39, 83]
            else
              if i.val < 41 then
                [40, 84]
              else
                [41, 85]
          else
            if i.val < 43 then
              [42, 86]
            else
              if i.val < 44 then
                [43, 87]
              else
                [44, 88]
  else
    if i.val < 67 then
      if i.val < 56 then
        if i.val < 50 then
          if i.val < 47 then
            if i.val < 46 then
              [0, 45, 89]
            else
              [1, 46]
          else
            if i.val < 48 then
              [2, 47]
            else
              if i.val < 49 then
                [3, 48]
              else
                [4, 49]
        else
          if i.val < 53 then
            if i.val < 51 then
              [5, 50]
            else
              if i.val < 52 then
                [6, 51]
              else
                [7, 52]
          else
            if i.val < 54 then
              [8, 53]
            else
              if i.val < 55 then
                [9, 54]
              else
                [10, 55]
      else
        if i.val < 61 then
          if i.val < 58 then
            if i.val < 57 then
              [11, 56]
            else
              [12, 57]
          else
            if i.val < 59 then
              [13, 58]
            else
              if i.val < 60 then
                [14, 59]
              else
                [15]
        else
          if i.val < 64 then
            if i.val < 62 then
              [16, 60]
            else
              if i.val < 63 then
                [17, 61]
              else
                [18, 62]
          else
            if i.val < 65 then
              [19, 63]
            else
              if i.val < 66 then
                [20, 64]
              else
                [21, 65]
    else
      if i.val < 78 then
        if i.val < 72 then
          if i.val < 69 then
            if i.val < 68 then
              [22, 66]
            else
              [23, 67]
          else
            if i.val < 70 then
              [24, 68]
            else
              if i.val < 71 then
                [25, 69]
              else
                [26, 70]
        else
          if i.val < 75 then
            if i.val < 73 then
              [27, 71]
            else
              if i.val < 74 then
                [28, 72]
              else
                [29, 73]
          else
            if i.val < 76 then
              [30, 74, 75]
            else
              if i.val < 77 then
                [31, 76]
              else
                [32, 77]
      else
        if i.val < 84 then
          if i.val < 81 then
            if i.val < 79 then
              [33, 78]
            else
              if i.val < 80 then
                [34, 79]
              else
                [35, 80]
          else
            if i.val < 82 then
              [36, 81]
            else
              if i.val < 83 then
                [37, 82]
              else
                [38, 83]
        else
          if i.val < 87 then
            if i.val < 85 then
              [39, 84]
            else
              if i.val < 86 then
                [40, 85]
              else
                [41, 86]
          else
            if i.val < 88 then
              [42, 87]
            else
              if i.val < 89 then
                [43, 88]
              else
                [44, 89]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 90) :=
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
