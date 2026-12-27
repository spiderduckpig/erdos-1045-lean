module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter106
public import Diameter.StationaryGrid106

@[expose] public section

namespace Erdos1045.Stationary.Order106

open Grid

def localRows : Rows 106 := fun i =>
  if i.val < 53 then
    if i.val < 26 then
      if i.val < 13 then
        if i.val < 6 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 53]
              else
                [2, 54]
          else
            if i.val < 4 then
              [3, 55]
            else
              if i.val < 5 then
                [4, 56]
              else
                [5, 57]
        else
          if i.val < 9 then
            if i.val < 7 then
              [6, 58]
            else
              if i.val < 8 then
                [7, 59]
              else
                [8, 60]
          else
            if i.val < 11 then
              if i.val < 10 then
                [9, 61]
              else
                [10, 62]
            else
              if i.val < 12 then
                [11, 63]
              else
                [12, 64]
      else
        if i.val < 19 then
          if i.val < 16 then
            if i.val < 14 then
              [13, 65]
            else
              if i.val < 15 then
                [14, 66]
              else
                [15, 67]
          else
            if i.val < 17 then
              [16, 68]
            else
              if i.val < 18 then
                [17, 69]
              else
                [18, 70, 71]
        else
          if i.val < 22 then
            if i.val < 20 then
              [19, 72]
            else
              if i.val < 21 then
                [20, 73]
              else
                [21, 74]
          else
            if i.val < 24 then
              if i.val < 23 then
                [22, 75]
              else
                [23, 76]
            else
              if i.val < 25 then
                [24, 77]
              else
                [25, 78]
    else
      if i.val < 39 then
        if i.val < 32 then
          if i.val < 29 then
            if i.val < 27 then
              [26, 79]
            else
              if i.val < 28 then
                [27, 80]
              else
                [28, 81]
          else
            if i.val < 30 then
              [29, 82]
            else
              if i.val < 31 then
                [30, 83]
              else
                [31, 84]
        else
          if i.val < 35 then
            if i.val < 33 then
              [32, 85]
            else
              if i.val < 34 then
                [33, 86]
              else
                [34, 87]
          else
            if i.val < 37 then
              if i.val < 36 then
                [35]
              else
                [36, 88]
            else
              if i.val < 38 then
                [37, 89]
              else
                [38, 90]
      else
        if i.val < 46 then
          if i.val < 42 then
            if i.val < 40 then
              [39, 91]
            else
              if i.val < 41 then
                [40, 92]
              else
                [41, 93]
          else
            if i.val < 44 then
              if i.val < 43 then
                [42, 94]
              else
                [43, 95]
            else
              if i.val < 45 then
                [44, 96]
              else
                [45, 97]
        else
          if i.val < 49 then
            if i.val < 47 then
              [46, 98]
            else
              if i.val < 48 then
                [47, 99]
              else
                [48, 100]
          else
            if i.val < 51 then
              if i.val < 50 then
                [49, 101]
              else
                [50, 102]
            else
              if i.val < 52 then
                [51, 103]
              else
                [52, 104]
  else
    if i.val < 79 then
      if i.val < 66 then
        if i.val < 59 then
          if i.val < 56 then
            if i.val < 54 then
              [0, 53, 105]
            else
              if i.val < 55 then
                [1, 54]
              else
                [2, 55]
          else
            if i.val < 57 then
              [3, 56]
            else
              if i.val < 58 then
                [4, 57]
              else
                [5, 58]
        else
          if i.val < 62 then
            if i.val < 60 then
              [6, 59]
            else
              if i.val < 61 then
                [7, 60]
              else
                [8, 61]
          else
            if i.val < 64 then
              if i.val < 63 then
                [9, 62]
              else
                [10, 63]
            else
              if i.val < 65 then
                [11, 64]
              else
                [12, 65]
      else
        if i.val < 72 then
          if i.val < 69 then
            if i.val < 67 then
              [13, 66]
            else
              if i.val < 68 then
                [14, 67]
              else
                [15, 68]
          else
            if i.val < 70 then
              [16, 69]
            else
              if i.val < 71 then
                [17, 70]
              else
                [18]
        else
          if i.val < 75 then
            if i.val < 73 then
              [19, 71]
            else
              if i.val < 74 then
                [20, 72]
              else
                [21, 73]
          else
            if i.val < 77 then
              if i.val < 76 then
                [22, 74]
              else
                [23, 75]
            else
              if i.val < 78 then
                [24, 76]
              else
                [25, 77]
    else
      if i.val < 92 then
        if i.val < 85 then
          if i.val < 82 then
            if i.val < 80 then
              [26, 78]
            else
              if i.val < 81 then
                [27, 79]
              else
                [28, 80]
          else
            if i.val < 83 then
              [29, 81]
            else
              if i.val < 84 then
                [30, 82]
              else
                [31, 83]
        else
          if i.val < 88 then
            if i.val < 86 then
              [32, 84]
            else
              if i.val < 87 then
                [33, 85]
              else
                [34, 86]
          else
            if i.val < 90 then
              if i.val < 89 then
                [35, 87, 88]
              else
                [36, 89]
            else
              if i.val < 91 then
                [37, 90]
              else
                [38, 91]
      else
        if i.val < 99 then
          if i.val < 95 then
            if i.val < 93 then
              [39, 92]
            else
              if i.val < 94 then
                [40, 93]
              else
                [41, 94]
          else
            if i.val < 97 then
              if i.val < 96 then
                [42, 95]
              else
                [43, 96]
            else
              if i.val < 98 then
                [44, 97]
              else
                [45, 98]
        else
          if i.val < 102 then
            if i.val < 100 then
              [46, 99]
            else
              if i.val < 101 then
                [47, 100]
              else
                [48, 101]
          else
            if i.val < 104 then
              if i.val < 103 then
                [49, 102]
              else
                [50, 103]
            else
              if i.val < 105 then
                [51, 104]
              else
                [52, 105]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 106) :=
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

end Erdos1045.Stationary.Order106
