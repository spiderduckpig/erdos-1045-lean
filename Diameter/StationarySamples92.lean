module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter92
public import Diameter.StationaryGrid92

@[expose] public section

namespace Erdos1045.Stationary.Order92

open Grid

def localRows : Rows 92 := fun i =>
  if i.val < 46 then
    if i.val < 23 then
      if i.val < 11 then
        if i.val < 5 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 46]
          else
            if i.val < 3 then
              [2, 47]
            else
              if i.val < 4 then
                [3, 48]
              else
                [4, 49]
        else
          if i.val < 8 then
            if i.val < 6 then
              [5, 50]
            else
              if i.val < 7 then
                [6, 51]
              else
                [7, 52]
          else
            if i.val < 9 then
              [8, 53]
            else
              if i.val < 10 then
                [9, 54]
              else
                [10, 55]
      else
        if i.val < 17 then
          if i.val < 14 then
            if i.val < 12 then
              [11, 56]
            else
              if i.val < 13 then
                [12, 57]
              else
                [13, 58]
          else
            if i.val < 15 then
              [14, 59]
            else
              if i.val < 16 then
                [15, 60, 61]
              else
                [16, 62]
        else
          if i.val < 20 then
            if i.val < 18 then
              [17, 63]
            else
              if i.val < 19 then
                [18, 64]
              else
                [19, 65]
          else
            if i.val < 21 then
              [20, 66]
            else
              if i.val < 22 then
                [21, 67]
              else
                [22, 68]
    else
      if i.val < 34 then
        if i.val < 28 then
          if i.val < 25 then
            if i.val < 24 then
              [23, 69]
            else
              [24, 70]
          else
            if i.val < 26 then
              [25, 71]
            else
              if i.val < 27 then
                [26, 72]
              else
                [27, 73]
        else
          if i.val < 31 then
            if i.val < 29 then
              [28, 74]
            else
              if i.val < 30 then
                [29, 75]
              else
                [30, 76]
          else
            if i.val < 32 then
              [31]
            else
              if i.val < 33 then
                [32, 77]
              else
                [33, 78]
      else
        if i.val < 40 then
          if i.val < 37 then
            if i.val < 35 then
              [34, 79]
            else
              if i.val < 36 then
                [35, 80]
              else
                [36, 81]
          else
            if i.val < 38 then
              [37, 82]
            else
              if i.val < 39 then
                [38, 83]
              else
                [39, 84]
        else
          if i.val < 43 then
            if i.val < 41 then
              [40, 85]
            else
              if i.val < 42 then
                [41, 86]
              else
                [42, 87]
          else
            if i.val < 44 then
              [43, 88]
            else
              if i.val < 45 then
                [44, 89]
              else
                [45, 90]
  else
    if i.val < 69 then
      if i.val < 57 then
        if i.val < 51 then
          if i.val < 48 then
            if i.val < 47 then
              [0, 46, 91]
            else
              [1, 47]
          else
            if i.val < 49 then
              [2, 48]
            else
              if i.val < 50 then
                [3, 49]
              else
                [4, 50]
        else
          if i.val < 54 then
            if i.val < 52 then
              [5, 51]
            else
              if i.val < 53 then
                [6, 52]
              else
                [7, 53]
          else
            if i.val < 55 then
              [8, 54]
            else
              if i.val < 56 then
                [9, 55]
              else
                [10, 56]
      else
        if i.val < 63 then
          if i.val < 60 then
            if i.val < 58 then
              [11, 57]
            else
              if i.val < 59 then
                [12, 58]
              else
                [13, 59]
          else
            if i.val < 61 then
              [14, 60]
            else
              if i.val < 62 then
                [15]
              else
                [16, 61]
        else
          if i.val < 66 then
            if i.val < 64 then
              [17, 62]
            else
              if i.val < 65 then
                [18, 63]
              else
                [19, 64]
          else
            if i.val < 67 then
              [20, 65]
            else
              if i.val < 68 then
                [21, 66]
              else
                [22, 67]
    else
      if i.val < 80 then
        if i.val < 74 then
          if i.val < 71 then
            if i.val < 70 then
              [23, 68]
            else
              [24, 69]
          else
            if i.val < 72 then
              [25, 70]
            else
              if i.val < 73 then
                [26, 71]
              else
                [27, 72]
        else
          if i.val < 77 then
            if i.val < 75 then
              [28, 73]
            else
              if i.val < 76 then
                [29, 74]
              else
                [30, 75]
          else
            if i.val < 78 then
              [31, 76, 77]
            else
              if i.val < 79 then
                [32, 78]
              else
                [33, 79]
      else
        if i.val < 86 then
          if i.val < 83 then
            if i.val < 81 then
              [34, 80]
            else
              if i.val < 82 then
                [35, 81]
              else
                [36, 82]
          else
            if i.val < 84 then
              [37, 83]
            else
              if i.val < 85 then
                [38, 84]
              else
                [39, 85]
        else
          if i.val < 89 then
            if i.val < 87 then
              [40, 86]
            else
              if i.val < 88 then
                [41, 87]
              else
                [42, 88]
          else
            if i.val < 90 then
              [43, 89]
            else
              if i.val < 91 then
                [44, 90]
              else
                [45, 91]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 92) :=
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
theorem checkedFrom270 : Segment sampleCheck 270 275 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom275 : Segment sampleCheck 275 279 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 92 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 66 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom5 checkedFrom10)) (Grid.Segment.join (Grid.Segment.join checkedFrom15 checkedFrom20) (Grid.Segment.join checkedFrom25 checkedFrom30))) (Grid.Segment.join (Grid.Segment.join checkedFrom35 (Grid.Segment.join checkedFrom40 checkedFrom45)) (Grid.Segment.join (Grid.Segment.join checkedFrom50 checkedFrom55) (Grid.Segment.join checkedFrom60 checkedFrom65)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom70 (Grid.Segment.join checkedFrom75 checkedFrom80)) (Grid.Segment.join (Grid.Segment.join checkedFrom85 checkedFrom90) (Grid.Segment.join checkedFrom95 checkedFrom100))) (Grid.Segment.join (Grid.Segment.join checkedFrom105 (Grid.Segment.join checkedFrom110 checkedFrom115)) (Grid.Segment.join (Grid.Segment.join checkedFrom120 checkedFrom125) (Grid.Segment.join checkedFrom130 checkedFrom135))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom140 (Grid.Segment.join checkedFrom145 checkedFrom150)) (Grid.Segment.join (Grid.Segment.join checkedFrom155 checkedFrom160) (Grid.Segment.join checkedFrom165 checkedFrom170))) (Grid.Segment.join (Grid.Segment.join checkedFrom175 (Grid.Segment.join checkedFrom180 checkedFrom185)) (Grid.Segment.join (Grid.Segment.join checkedFrom190 checkedFrom195) (Grid.Segment.join checkedFrom200 checkedFrom205)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom210 (Grid.Segment.join checkedFrom215 checkedFrom220)) (Grid.Segment.join (Grid.Segment.join checkedFrom225 checkedFrom230) (Grid.Segment.join checkedFrom235 checkedFrom240))) (Grid.Segment.join (Grid.Segment.join checkedFrom245 (Grid.Segment.join checkedFrom250 checkedFrom255)) (Grid.Segment.join (Grid.Segment.join checkedFrom260 checkedFrom265) (Grid.Segment.join checkedFrom270 checkedFrom275))))))

end Erdos1045.Stationary.Order92
