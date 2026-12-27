module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter98
public import Diameter.StationaryGrid98

@[expose] public section

namespace Erdos1045.Stationary.Order98

open Grid

def localRows : Rows 98 := fun i =>
  if i.val < 49 then
    if i.val < 24 then
      if i.val < 12 then
        if i.val < 6 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 49]
              else
                [2, 50]
          else
            if i.val < 4 then
              [3, 51]
            else
              if i.val < 5 then
                [4, 52]
              else
                [5, 53]
        else
          if i.val < 9 then
            if i.val < 7 then
              [6, 54]
            else
              if i.val < 8 then
                [7, 55]
              else
                [8, 56]
          else
            if i.val < 10 then
              [9, 57]
            else
              if i.val < 11 then
                [10, 58]
              else
                [11, 59]
      else
        if i.val < 18 then
          if i.val < 15 then
            if i.val < 13 then
              [12, 60]
            else
              if i.val < 14 then
                [13, 61]
              else
                [14, 62]
          else
            if i.val < 16 then
              [15, 63]
            else
              if i.val < 17 then
                [16, 64, 65]
              else
                [17, 66]
        else
          if i.val < 21 then
            if i.val < 19 then
              [18, 67]
            else
              if i.val < 20 then
                [19, 68]
              else
                [20, 69]
          else
            if i.val < 22 then
              [21, 70]
            else
              if i.val < 23 then
                [22, 71]
              else
                [23, 72]
    else
      if i.val < 36 then
        if i.val < 30 then
          if i.val < 27 then
            if i.val < 25 then
              [24, 73]
            else
              if i.val < 26 then
                [25, 74]
              else
                [26, 75]
          else
            if i.val < 28 then
              [27, 76]
            else
              if i.val < 29 then
                [28, 77]
              else
                [29, 78]
        else
          if i.val < 33 then
            if i.val < 31 then
              [30, 79]
            else
              if i.val < 32 then
                [31, 80]
              else
                [32, 81]
          else
            if i.val < 34 then
              [33]
            else
              if i.val < 35 then
                [34, 82]
              else
                [35, 83]
      else
        if i.val < 42 then
          if i.val < 39 then
            if i.val < 37 then
              [36, 84]
            else
              if i.val < 38 then
                [37, 85]
              else
                [38, 86]
          else
            if i.val < 40 then
              [39, 87]
            else
              if i.val < 41 then
                [40, 88]
              else
                [41, 89]
        else
          if i.val < 45 then
            if i.val < 43 then
              [42, 90]
            else
              if i.val < 44 then
                [43, 91]
              else
                [44, 92]
          else
            if i.val < 47 then
              if i.val < 46 then
                [45, 93]
              else
                [46, 94]
            else
              if i.val < 48 then
                [47, 95]
              else
                [48, 96]
  else
    if i.val < 73 then
      if i.val < 61 then
        if i.val < 55 then
          if i.val < 52 then
            if i.val < 50 then
              [0, 49, 97]
            else
              if i.val < 51 then
                [1, 50]
              else
                [2, 51]
          else
            if i.val < 53 then
              [3, 52]
            else
              if i.val < 54 then
                [4, 53]
              else
                [5, 54]
        else
          if i.val < 58 then
            if i.val < 56 then
              [6, 55]
            else
              if i.val < 57 then
                [7, 56]
              else
                [8, 57]
          else
            if i.val < 59 then
              [9, 58]
            else
              if i.val < 60 then
                [10, 59]
              else
                [11, 60]
      else
        if i.val < 67 then
          if i.val < 64 then
            if i.val < 62 then
              [12, 61]
            else
              if i.val < 63 then
                [13, 62]
              else
                [14, 63]
          else
            if i.val < 65 then
              [15, 64]
            else
              if i.val < 66 then
                [16]
              else
                [17, 65]
        else
          if i.val < 70 then
            if i.val < 68 then
              [18, 66]
            else
              if i.val < 69 then
                [19, 67]
              else
                [20, 68]
          else
            if i.val < 71 then
              [21, 69]
            else
              if i.val < 72 then
                [22, 70]
              else
                [23, 71]
    else
      if i.val < 85 then
        if i.val < 79 then
          if i.val < 76 then
            if i.val < 74 then
              [24, 72]
            else
              if i.val < 75 then
                [25, 73]
              else
                [26, 74]
          else
            if i.val < 77 then
              [27, 75]
            else
              if i.val < 78 then
                [28, 76]
              else
                [29, 77]
        else
          if i.val < 82 then
            if i.val < 80 then
              [30, 78]
            else
              if i.val < 81 then
                [31, 79]
              else
                [32, 80]
          else
            if i.val < 83 then
              [33, 81, 82]
            else
              if i.val < 84 then
                [34, 83]
              else
                [35, 84]
      else
        if i.val < 91 then
          if i.val < 88 then
            if i.val < 86 then
              [36, 85]
            else
              if i.val < 87 then
                [37, 86]
              else
                [38, 87]
          else
            if i.val < 89 then
              [39, 88]
            else
              if i.val < 90 then
                [40, 89]
              else
                [41, 90]
        else
          if i.val < 94 then
            if i.val < 92 then
              [42, 91]
            else
              if i.val < 93 then
                [43, 92]
              else
                [44, 93]
          else
            if i.val < 96 then
              if i.val < 95 then
                [45, 94]
              else
                [46, 95]
            else
              if i.val < 97 then
                [47, 96]
              else
                [48, 97]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 98) :=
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
