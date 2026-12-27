module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter116
public import Diameter.StationaryGrid116

@[expose] public section

namespace Erdos1045.Stationary.Order116

open Grid

def localRows : Rows 116 := fun i =>
  if i.val < 58 then
    if i.val < 29 then
      if i.val < 14 then
        if i.val < 7 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 58]
              else
                [2, 59]
          else
            if i.val < 5 then
              if i.val < 4 then
                [3, 60]
              else
                [4, 61]
            else
              if i.val < 6 then
                [5, 62]
              else
                [6, 63]
        else
          if i.val < 10 then
            if i.val < 8 then
              [7, 64]
            else
              if i.val < 9 then
                [8, 65]
              else
                [9, 66]
          else
            if i.val < 12 then
              if i.val < 11 then
                [10, 67]
              else
                [11, 68]
            else
              if i.val < 13 then
                [12, 69]
              else
                [13, 70]
      else
        if i.val < 21 then
          if i.val < 17 then
            if i.val < 15 then
              [14, 71]
            else
              if i.val < 16 then
                [15, 72]
              else
                [16, 73]
          else
            if i.val < 19 then
              if i.val < 18 then
                [17, 74]
              else
                [18, 75]
            else
              if i.val < 20 then
                [19, 76, 77]
              else
                [20, 78]
        else
          if i.val < 25 then
            if i.val < 23 then
              if i.val < 22 then
                [21, 79]
              else
                [22, 80]
            else
              if i.val < 24 then
                [23, 81]
              else
                [24, 82]
          else
            if i.val < 27 then
              if i.val < 26 then
                [25, 83]
              else
                [26, 84]
            else
              if i.val < 28 then
                [27, 85]
              else
                [28, 86]
    else
      if i.val < 43 then
        if i.val < 36 then
          if i.val < 32 then
            if i.val < 30 then
              [29, 87]
            else
              if i.val < 31 then
                [30, 88]
              else
                [31, 89]
          else
            if i.val < 34 then
              if i.val < 33 then
                [32, 90]
              else
                [33, 91]
            else
              if i.val < 35 then
                [34, 92]
              else
                [35, 93]
        else
          if i.val < 39 then
            if i.val < 37 then
              [36, 94]
            else
              if i.val < 38 then
                [37, 95]
              else
                [38, 96]
          else
            if i.val < 41 then
              if i.val < 40 then
                [39]
              else
                [40, 97]
            else
              if i.val < 42 then
                [41, 98]
              else
                [42, 99]
      else
        if i.val < 50 then
          if i.val < 46 then
            if i.val < 44 then
              [43, 100]
            else
              if i.val < 45 then
                [44, 101]
              else
                [45, 102]
          else
            if i.val < 48 then
              if i.val < 47 then
                [46, 103]
              else
                [47, 104]
            else
              if i.val < 49 then
                [48, 105]
              else
                [49, 106]
        else
          if i.val < 54 then
            if i.val < 52 then
              if i.val < 51 then
                [50, 107]
              else
                [51, 108]
            else
              if i.val < 53 then
                [52, 109]
              else
                [53, 110]
          else
            if i.val < 56 then
              if i.val < 55 then
                [54, 111]
              else
                [55, 112]
            else
              if i.val < 57 then
                [56, 113]
              else
                [57, 114]
  else
    if i.val < 87 then
      if i.val < 72 then
        if i.val < 65 then
          if i.val < 61 then
            if i.val < 59 then
              [0, 58, 115]
            else
              if i.val < 60 then
                [1, 59]
              else
                [2, 60]
          else
            if i.val < 63 then
              if i.val < 62 then
                [3, 61]
              else
                [4, 62]
            else
              if i.val < 64 then
                [5, 63]
              else
                [6, 64]
        else
          if i.val < 68 then
            if i.val < 66 then
              [7, 65]
            else
              if i.val < 67 then
                [8, 66]
              else
                [9, 67]
          else
            if i.val < 70 then
              if i.val < 69 then
                [10, 68]
              else
                [11, 69]
            else
              if i.val < 71 then
                [12, 70]
              else
                [13, 71]
      else
        if i.val < 79 then
          if i.val < 75 then
            if i.val < 73 then
              [14, 72]
            else
              if i.val < 74 then
                [15, 73]
              else
                [16, 74]
          else
            if i.val < 77 then
              if i.val < 76 then
                [17, 75]
              else
                [18, 76]
            else
              if i.val < 78 then
                [19]
              else
                [20, 77]
        else
          if i.val < 83 then
            if i.val < 81 then
              if i.val < 80 then
                [21, 78]
              else
                [22, 79]
            else
              if i.val < 82 then
                [23, 80]
              else
                [24, 81]
          else
            if i.val < 85 then
              if i.val < 84 then
                [25, 82]
              else
                [26, 83]
            else
              if i.val < 86 then
                [27, 84]
              else
                [28, 85]
    else
      if i.val < 101 then
        if i.val < 94 then
          if i.val < 90 then
            if i.val < 88 then
              [29, 86]
            else
              if i.val < 89 then
                [30, 87]
              else
                [31, 88]
          else
            if i.val < 92 then
              if i.val < 91 then
                [32, 89]
              else
                [33, 90]
            else
              if i.val < 93 then
                [34, 91]
              else
                [35, 92]
        else
          if i.val < 97 then
            if i.val < 95 then
              [36, 93]
            else
              if i.val < 96 then
                [37, 94]
              else
                [38, 95]
          else
            if i.val < 99 then
              if i.val < 98 then
                [39, 96, 97]
              else
                [40, 98]
            else
              if i.val < 100 then
                [41, 99]
              else
                [42, 100]
      else
        if i.val < 108 then
          if i.val < 104 then
            if i.val < 102 then
              [43, 101]
            else
              if i.val < 103 then
                [44, 102]
              else
                [45, 103]
          else
            if i.val < 106 then
              if i.val < 105 then
                [46, 104]
              else
                [47, 105]
            else
              if i.val < 107 then
                [48, 106]
              else
                [49, 107]
        else
          if i.val < 112 then
            if i.val < 110 then
              if i.val < 109 then
                [50, 108]
              else
                [51, 109]
            else
              if i.val < 111 then
                [52, 110]
              else
                [53, 111]
          else
            if i.val < 114 then
              if i.val < 113 then
                [54, 112]
              else
                [55, 113]
            else
              if i.val < 115 then
                [56, 114]
              else
                [57, 115]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 116) :=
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

end Erdos1045.Stationary.Order116
