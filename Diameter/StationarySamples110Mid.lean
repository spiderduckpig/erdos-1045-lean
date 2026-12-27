module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter110
public import Diameter.StationaryGrid110

@[expose] public section

namespace Erdos1045.Stationary.Order110

open Grid

def localRows : Rows 110 := fun i =>
  if i.val < 55 then
    if i.val < 27 then
      if i.val < 13 then
        if i.val < 6 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 55]
              else
                [2, 56]
          else
            if i.val < 4 then
              [3, 57]
            else
              if i.val < 5 then
                [4, 58]
              else
                [5, 59]
        else
          if i.val < 9 then
            if i.val < 7 then
              [6, 60]
            else
              if i.val < 8 then
                [7, 61]
              else
                [8, 62]
          else
            if i.val < 11 then
              if i.val < 10 then
                [9, 63]
              else
                [10, 64]
            else
              if i.val < 12 then
                [11, 65]
              else
                [12, 66]
      else
        if i.val < 20 then
          if i.val < 16 then
            if i.val < 14 then
              [13, 67]
            else
              if i.val < 15 then
                [14, 68]
              else
                [15, 69]
          else
            if i.val < 18 then
              if i.val < 17 then
                [16, 70]
              else
                [17, 71]
            else
              if i.val < 19 then
                [18, 72, 73]
              else
                [19, 74]
        else
          if i.val < 23 then
            if i.val < 21 then
              [20, 75]
            else
              if i.val < 22 then
                [21, 76]
              else
                [22, 77]
          else
            if i.val < 25 then
              if i.val < 24 then
                [23, 78]
              else
                [24, 79]
            else
              if i.val < 26 then
                [25, 80]
              else
                [26, 81]
    else
      if i.val < 41 then
        if i.val < 34 then
          if i.val < 30 then
            if i.val < 28 then
              [27, 82]
            else
              if i.val < 29 then
                [28, 83]
              else
                [29, 84]
          else
            if i.val < 32 then
              if i.val < 31 then
                [30, 85]
              else
                [31, 86]
            else
              if i.val < 33 then
                [32, 87]
              else
                [33, 88]
        else
          if i.val < 37 then
            if i.val < 35 then
              [34, 89]
            else
              if i.val < 36 then
                [35, 90]
              else
                [36, 91]
          else
            if i.val < 39 then
              if i.val < 38 then
                [37]
              else
                [38, 92]
            else
              if i.val < 40 then
                [39, 93]
              else
                [40, 94]
      else
        if i.val < 48 then
          if i.val < 44 then
            if i.val < 42 then
              [41, 95]
            else
              if i.val < 43 then
                [42, 96]
              else
                [43, 97]
          else
            if i.val < 46 then
              if i.val < 45 then
                [44, 98]
              else
                [45, 99]
            else
              if i.val < 47 then
                [46, 100]
              else
                [47, 101]
        else
          if i.val < 51 then
            if i.val < 49 then
              [48, 102]
            else
              if i.val < 50 then
                [49, 103]
              else
                [50, 104]
          else
            if i.val < 53 then
              if i.val < 52 then
                [51, 105]
              else
                [52, 106]
            else
              if i.val < 54 then
                [53, 107]
              else
                [54, 108]
  else
    if i.val < 82 then
      if i.val < 68 then
        if i.val < 61 then
          if i.val < 58 then
            if i.val < 56 then
              [0, 55, 109]
            else
              if i.val < 57 then
                [1, 56]
              else
                [2, 57]
          else
            if i.val < 59 then
              [3, 58]
            else
              if i.val < 60 then
                [4, 59]
              else
                [5, 60]
        else
          if i.val < 64 then
            if i.val < 62 then
              [6, 61]
            else
              if i.val < 63 then
                [7, 62]
              else
                [8, 63]
          else
            if i.val < 66 then
              if i.val < 65 then
                [9, 64]
              else
                [10, 65]
            else
              if i.val < 67 then
                [11, 66]
              else
                [12, 67]
      else
        if i.val < 75 then
          if i.val < 71 then
            if i.val < 69 then
              [13, 68]
            else
              if i.val < 70 then
                [14, 69]
              else
                [15, 70]
          else
            if i.val < 73 then
              if i.val < 72 then
                [16, 71]
              else
                [17, 72]
            else
              if i.val < 74 then
                [18]
              else
                [19, 73]
        else
          if i.val < 78 then
            if i.val < 76 then
              [20, 74]
            else
              if i.val < 77 then
                [21, 75]
              else
                [22, 76]
          else
            if i.val < 80 then
              if i.val < 79 then
                [23, 77]
              else
                [24, 78]
            else
              if i.val < 81 then
                [25, 79]
              else
                [26, 80]
    else
      if i.val < 96 then
        if i.val < 89 then
          if i.val < 85 then
            if i.val < 83 then
              [27, 81]
            else
              if i.val < 84 then
                [28, 82]
              else
                [29, 83]
          else
            if i.val < 87 then
              if i.val < 86 then
                [30, 84]
              else
                [31, 85]
            else
              if i.val < 88 then
                [32, 86]
              else
                [33, 87]
        else
          if i.val < 92 then
            if i.val < 90 then
              [34, 88]
            else
              if i.val < 91 then
                [35, 89]
              else
                [36, 90]
          else
            if i.val < 94 then
              if i.val < 93 then
                [37, 91, 92]
              else
                [38, 93]
            else
              if i.val < 95 then
                [39, 94]
              else
                [40, 95]
      else
        if i.val < 103 then
          if i.val < 99 then
            if i.val < 97 then
              [41, 96]
            else
              if i.val < 98 then
                [42, 97]
              else
                [43, 98]
          else
            if i.val < 101 then
              if i.val < 100 then
                [44, 99]
              else
                [45, 100]
            else
              if i.val < 102 then
                [46, 101]
              else
                [47, 102]
        else
          if i.val < 106 then
            if i.val < 104 then
              [48, 103]
            else
              if i.val < 105 then
                [49, 104]
              else
                [50, 105]
          else
            if i.val < 108 then
              if i.val < 107 then
                [51, 106]
              else
                [52, 107]
            else
              if i.val < 109 then
                [53, 108]
              else
                [54, 109]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 110) :=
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

end Erdos1045.Stationary.Order110
