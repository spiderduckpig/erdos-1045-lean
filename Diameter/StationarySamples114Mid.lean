module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter114
public import Diameter.StationaryGrid114

@[expose] public section

namespace Erdos1045.Stationary.Order114

open Grid

def localRows : Rows 114 := fun i =>
  if i.val < 57 then
    if i.val < 28 then
      if i.val < 14 then
        if i.val < 7 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 57]
              else
                [2, 58]
          else
            if i.val < 5 then
              if i.val < 4 then
                [3, 59]
              else
                [4, 60]
            else
              if i.val < 6 then
                [5, 61]
              else
                [6, 62]
        else
          if i.val < 10 then
            if i.val < 8 then
              [7, 63]
            else
              if i.val < 9 then
                [8, 64]
              else
                [9, 65]
          else
            if i.val < 12 then
              if i.val < 11 then
                [10, 66]
              else
                [11, 67]
            else
              if i.val < 13 then
                [12, 68]
              else
                [13, 69]
      else
        if i.val < 21 then
          if i.val < 17 then
            if i.val < 15 then
              [14, 70]
            else
              if i.val < 16 then
                [15, 71]
              else
                [16, 72]
          else
            if i.val < 19 then
              if i.val < 18 then
                [17, 73]
              else
                [18, 74]
            else
              if i.val < 20 then
                [19, 75, 76]
              else
                [20, 77]
        else
          if i.val < 24 then
            if i.val < 22 then
              [21, 78]
            else
              if i.val < 23 then
                [22, 79]
              else
                [23, 80]
          else
            if i.val < 26 then
              if i.val < 25 then
                [24, 81]
              else
                [25, 82]
            else
              if i.val < 27 then
                [26, 83]
              else
                [27, 84]
    else
      if i.val < 42 then
        if i.val < 35 then
          if i.val < 31 then
            if i.val < 29 then
              [28, 85]
            else
              if i.val < 30 then
                [29, 86]
              else
                [30, 87]
          else
            if i.val < 33 then
              if i.val < 32 then
                [31, 88]
              else
                [32, 89]
            else
              if i.val < 34 then
                [33, 90]
              else
                [34, 91]
        else
          if i.val < 38 then
            if i.val < 36 then
              [35, 92]
            else
              if i.val < 37 then
                [36, 93]
              else
                [37, 94]
          else
            if i.val < 40 then
              if i.val < 39 then
                [38]
              else
                [39, 95]
            else
              if i.val < 41 then
                [40, 96]
              else
                [41, 97]
      else
        if i.val < 49 then
          if i.val < 45 then
            if i.val < 43 then
              [42, 98]
            else
              if i.val < 44 then
                [43, 99]
              else
                [44, 100]
          else
            if i.val < 47 then
              if i.val < 46 then
                [45, 101]
              else
                [46, 102]
            else
              if i.val < 48 then
                [47, 103]
              else
                [48, 104]
        else
          if i.val < 53 then
            if i.val < 51 then
              if i.val < 50 then
                [49, 105]
              else
                [50, 106]
            else
              if i.val < 52 then
                [51, 107]
              else
                [52, 108]
          else
            if i.val < 55 then
              if i.val < 54 then
                [53, 109]
              else
                [54, 110]
            else
              if i.val < 56 then
                [55, 111]
              else
                [56, 112]
  else
    if i.val < 85 then
      if i.val < 71 then
        if i.val < 64 then
          if i.val < 60 then
            if i.val < 58 then
              [0, 57, 113]
            else
              if i.val < 59 then
                [1, 58]
              else
                [2, 59]
          else
            if i.val < 62 then
              if i.val < 61 then
                [3, 60]
              else
                [4, 61]
            else
              if i.val < 63 then
                [5, 62]
              else
                [6, 63]
        else
          if i.val < 67 then
            if i.val < 65 then
              [7, 64]
            else
              if i.val < 66 then
                [8, 65]
              else
                [9, 66]
          else
            if i.val < 69 then
              if i.val < 68 then
                [10, 67]
              else
                [11, 68]
            else
              if i.val < 70 then
                [12, 69]
              else
                [13, 70]
      else
        if i.val < 78 then
          if i.val < 74 then
            if i.val < 72 then
              [14, 71]
            else
              if i.val < 73 then
                [15, 72]
              else
                [16, 73]
          else
            if i.val < 76 then
              if i.val < 75 then
                [17, 74]
              else
                [18, 75]
            else
              if i.val < 77 then
                [19]
              else
                [20, 76]
        else
          if i.val < 81 then
            if i.val < 79 then
              [21, 77]
            else
              if i.val < 80 then
                [22, 78]
              else
                [23, 79]
          else
            if i.val < 83 then
              if i.val < 82 then
                [24, 80]
              else
                [25, 81]
            else
              if i.val < 84 then
                [26, 82]
              else
                [27, 83]
    else
      if i.val < 99 then
        if i.val < 92 then
          if i.val < 88 then
            if i.val < 86 then
              [28, 84]
            else
              if i.val < 87 then
                [29, 85]
              else
                [30, 86]
          else
            if i.val < 90 then
              if i.val < 89 then
                [31, 87]
              else
                [32, 88]
            else
              if i.val < 91 then
                [33, 89]
              else
                [34, 90]
        else
          if i.val < 95 then
            if i.val < 93 then
              [35, 91]
            else
              if i.val < 94 then
                [36, 92]
              else
                [37, 93]
          else
            if i.val < 97 then
              if i.val < 96 then
                [38, 94, 95]
              else
                [39, 96]
            else
              if i.val < 98 then
                [40, 97]
              else
                [41, 98]
      else
        if i.val < 106 then
          if i.val < 102 then
            if i.val < 100 then
              [42, 99]
            else
              if i.val < 101 then
                [43, 100]
              else
                [44, 101]
          else
            if i.val < 104 then
              if i.val < 103 then
                [45, 102]
              else
                [46, 103]
            else
              if i.val < 105 then
                [47, 104]
              else
                [48, 105]
        else
          if i.val < 110 then
            if i.val < 108 then
              if i.val < 107 then
                [49, 106]
              else
                [50, 107]
            else
              if i.val < 109 then
                [51, 108]
              else
                [52, 109]
          else
            if i.val < 112 then
              if i.val < 111 then
                [53, 110]
              else
                [54, 111]
            else
              if i.val < 113 then
                [55, 112]
              else
                [56, 113]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 114) :=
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

end Erdos1045.Stationary.Order114
