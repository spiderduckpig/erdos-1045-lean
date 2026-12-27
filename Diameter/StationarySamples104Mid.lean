module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter104
public import Diameter.StationaryGrid104

@[expose] public section

namespace Erdos1045.Stationary.Order104

open Grid

def localRows : Rows 104 := fun i =>
  if i.val < 52 then
    if i.val < 26 then
      if i.val < 13 then
        if i.val < 6 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 52]
              else
                [2, 53]
          else
            if i.val < 4 then
              [3, 54]
            else
              if i.val < 5 then
                [4, 55]
              else
                [5, 56]
        else
          if i.val < 9 then
            if i.val < 7 then
              [6, 57]
            else
              if i.val < 8 then
                [7, 58]
              else
                [8, 59]
          else
            if i.val < 11 then
              if i.val < 10 then
                [9, 60]
              else
                [10, 61]
            else
              if i.val < 12 then
                [11, 62]
              else
                [12, 63]
      else
        if i.val < 19 then
          if i.val < 16 then
            if i.val < 14 then
              [13, 64]
            else
              if i.val < 15 then
                [14, 65]
              else
                [15, 66]
          else
            if i.val < 17 then
              [16, 67]
            else
              if i.val < 18 then
                [17, 68, 69]
              else
                [18, 70]
        else
          if i.val < 22 then
            if i.val < 20 then
              [19, 71]
            else
              if i.val < 21 then
                [20, 72]
              else
                [21, 73]
          else
            if i.val < 24 then
              if i.val < 23 then
                [22, 74]
              else
                [23, 75]
            else
              if i.val < 25 then
                [24, 76]
              else
                [25, 77]
    else
      if i.val < 39 then
        if i.val < 32 then
          if i.val < 29 then
            if i.val < 27 then
              [26, 78]
            else
              if i.val < 28 then
                [27, 79]
              else
                [28, 80]
          else
            if i.val < 30 then
              [29, 81]
            else
              if i.val < 31 then
                [30, 82]
              else
                [31, 83]
        else
          if i.val < 35 then
            if i.val < 33 then
              [32, 84]
            else
              if i.val < 34 then
                [33, 85]
              else
                [34, 86]
          else
            if i.val < 37 then
              if i.val < 36 then
                [35]
              else
                [36, 87]
            else
              if i.val < 38 then
                [37, 88]
              else
                [38, 89]
      else
        if i.val < 45 then
          if i.val < 42 then
            if i.val < 40 then
              [39, 90]
            else
              if i.val < 41 then
                [40, 91]
              else
                [41, 92]
          else
            if i.val < 43 then
              [42, 93]
            else
              if i.val < 44 then
                [43, 94]
              else
                [44, 95]
        else
          if i.val < 48 then
            if i.val < 46 then
              [45, 96]
            else
              if i.val < 47 then
                [46, 97]
              else
                [47, 98]
          else
            if i.val < 50 then
              if i.val < 49 then
                [48, 99]
              else
                [49, 100]
            else
              if i.val < 51 then
                [50, 101]
              else
                [51, 102]
  else
    if i.val < 78 then
      if i.val < 65 then
        if i.val < 58 then
          if i.val < 55 then
            if i.val < 53 then
              [0, 52, 103]
            else
              if i.val < 54 then
                [1, 53]
              else
                [2, 54]
          else
            if i.val < 56 then
              [3, 55]
            else
              if i.val < 57 then
                [4, 56]
              else
                [5, 57]
        else
          if i.val < 61 then
            if i.val < 59 then
              [6, 58]
            else
              if i.val < 60 then
                [7, 59]
              else
                [8, 60]
          else
            if i.val < 63 then
              if i.val < 62 then
                [9, 61]
              else
                [10, 62]
            else
              if i.val < 64 then
                [11, 63]
              else
                [12, 64]
      else
        if i.val < 71 then
          if i.val < 68 then
            if i.val < 66 then
              [13, 65]
            else
              if i.val < 67 then
                [14, 66]
              else
                [15, 67]
          else
            if i.val < 69 then
              [16, 68]
            else
              if i.val < 70 then
                [17]
              else
                [18, 69]
        else
          if i.val < 74 then
            if i.val < 72 then
              [19, 70]
            else
              if i.val < 73 then
                [20, 71]
              else
                [21, 72]
          else
            if i.val < 76 then
              if i.val < 75 then
                [22, 73]
              else
                [23, 74]
            else
              if i.val < 77 then
                [24, 75]
              else
                [25, 76]
    else
      if i.val < 91 then
        if i.val < 84 then
          if i.val < 81 then
            if i.val < 79 then
              [26, 77]
            else
              if i.val < 80 then
                [27, 78]
              else
                [28, 79]
          else
            if i.val < 82 then
              [29, 80]
            else
              if i.val < 83 then
                [30, 81]
              else
                [31, 82]
        else
          if i.val < 87 then
            if i.val < 85 then
              [32, 83]
            else
              if i.val < 86 then
                [33, 84]
              else
                [34, 85]
          else
            if i.val < 89 then
              if i.val < 88 then
                [35, 86, 87]
              else
                [36, 88]
            else
              if i.val < 90 then
                [37, 89]
              else
                [38, 90]
      else
        if i.val < 97 then
          if i.val < 94 then
            if i.val < 92 then
              [39, 91]
            else
              if i.val < 93 then
                [40, 92]
              else
                [41, 93]
          else
            if i.val < 95 then
              [42, 94]
            else
              if i.val < 96 then
                [43, 95]
              else
                [44, 96]
        else
          if i.val < 100 then
            if i.val < 98 then
              [45, 97]
            else
              if i.val < 99 then
                [46, 98]
              else
                [47, 99]
          else
            if i.val < 102 then
              if i.val < 101 then
                [48, 100]
              else
                [49, 101]
            else
              if i.val < 103 then
                [50, 102]
              else
                [51, 103]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 104) :=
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

end Erdos1045.Stationary.Order104
