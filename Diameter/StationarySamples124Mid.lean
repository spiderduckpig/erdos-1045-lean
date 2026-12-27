module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter124
public import Diameter.StationaryGrid124

@[expose] public section

namespace Erdos1045.Stationary.Order124

open Grid

def localRows : Rows 124 := fun i =>
  if i.val < 62 then
    if i.val < 31 then
      if i.val < 15 then
        if i.val < 7 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 62]
              else
                [2, 63]
          else
            if i.val < 5 then
              if i.val < 4 then
                [3, 64]
              else
                [4, 65]
            else
              if i.val < 6 then
                [5, 66]
              else
                [6, 67]
        else
          if i.val < 11 then
            if i.val < 9 then
              if i.val < 8 then
                [7, 68]
              else
                [8, 69]
            else
              if i.val < 10 then
                [9, 70]
              else
                [10, 71]
          else
            if i.val < 13 then
              if i.val < 12 then
                [11, 72]
              else
                [12, 73]
            else
              if i.val < 14 then
                [13, 74]
              else
                [14, 75]
      else
        if i.val < 23 then
          if i.val < 19 then
            if i.val < 17 then
              if i.val < 16 then
                [15, 76]
              else
                [16, 77]
            else
              if i.val < 18 then
                [17, 78]
              else
                [18, 79]
          else
            if i.val < 21 then
              if i.val < 20 then
                [19, 80]
              else
                [20, 81]
            else
              if i.val < 22 then
                [21, 82, 83]
              else
                [22, 84]
        else
          if i.val < 27 then
            if i.val < 25 then
              if i.val < 24 then
                [23, 85]
              else
                [24, 86]
            else
              if i.val < 26 then
                [25, 87]
              else
                [26, 88]
          else
            if i.val < 29 then
              if i.val < 28 then
                [27, 89]
              else
                [28, 90]
            else
              if i.val < 30 then
                [29, 91]
              else
                [30, 92]
    else
      if i.val < 46 then
        if i.val < 38 then
          if i.val < 34 then
            if i.val < 32 then
              [31, 93]
            else
              if i.val < 33 then
                [32, 94]
              else
                [33, 95]
          else
            if i.val < 36 then
              if i.val < 35 then
                [34, 96]
              else
                [35, 97]
            else
              if i.val < 37 then
                [36, 98]
              else
                [37, 99]
        else
          if i.val < 42 then
            if i.val < 40 then
              if i.val < 39 then
                [38, 100]
              else
                [39, 101]
            else
              if i.val < 41 then
                [40, 102]
              else
                [41]
          else
            if i.val < 44 then
              if i.val < 43 then
                [42, 103]
              else
                [43, 104]
            else
              if i.val < 45 then
                [44, 105]
              else
                [45, 106]
      else
        if i.val < 54 then
          if i.val < 50 then
            if i.val < 48 then
              if i.val < 47 then
                [46, 107]
              else
                [47, 108]
            else
              if i.val < 49 then
                [48, 109]
              else
                [49, 110]
          else
            if i.val < 52 then
              if i.val < 51 then
                [50, 111]
              else
                [51, 112]
            else
              if i.val < 53 then
                [52, 113]
              else
                [53, 114]
        else
          if i.val < 58 then
            if i.val < 56 then
              if i.val < 55 then
                [54, 115]
              else
                [55, 116]
            else
              if i.val < 57 then
                [56, 117]
              else
                [57, 118]
          else
            if i.val < 60 then
              if i.val < 59 then
                [58, 119]
              else
                [59, 120]
            else
              if i.val < 61 then
                [60, 121]
              else
                [61, 122]
  else
    if i.val < 93 then
      if i.val < 77 then
        if i.val < 69 then
          if i.val < 65 then
            if i.val < 63 then
              [0, 62, 123]
            else
              if i.val < 64 then
                [1, 63]
              else
                [2, 64]
          else
            if i.val < 67 then
              if i.val < 66 then
                [3, 65]
              else
                [4, 66]
            else
              if i.val < 68 then
                [5, 67]
              else
                [6, 68]
        else
          if i.val < 73 then
            if i.val < 71 then
              if i.val < 70 then
                [7, 69]
              else
                [8, 70]
            else
              if i.val < 72 then
                [9, 71]
              else
                [10, 72]
          else
            if i.val < 75 then
              if i.val < 74 then
                [11, 73]
              else
                [12, 74]
            else
              if i.val < 76 then
                [13, 75]
              else
                [14, 76]
      else
        if i.val < 85 then
          if i.val < 81 then
            if i.val < 79 then
              if i.val < 78 then
                [15, 77]
              else
                [16, 78]
            else
              if i.val < 80 then
                [17, 79]
              else
                [18, 80]
          else
            if i.val < 83 then
              if i.val < 82 then
                [19, 81]
              else
                [20, 82]
            else
              if i.val < 84 then
                [21]
              else
                [22, 83]
        else
          if i.val < 89 then
            if i.val < 87 then
              if i.val < 86 then
                [23, 84]
              else
                [24, 85]
            else
              if i.val < 88 then
                [25, 86]
              else
                [26, 87]
          else
            if i.val < 91 then
              if i.val < 90 then
                [27, 88]
              else
                [28, 89]
            else
              if i.val < 92 then
                [29, 90]
              else
                [30, 91]
    else
      if i.val < 108 then
        if i.val < 100 then
          if i.val < 96 then
            if i.val < 94 then
              [31, 92]
            else
              if i.val < 95 then
                [32, 93]
              else
                [33, 94]
          else
            if i.val < 98 then
              if i.val < 97 then
                [34, 95]
              else
                [35, 96]
            else
              if i.val < 99 then
                [36, 97]
              else
                [37, 98]
        else
          if i.val < 104 then
            if i.val < 102 then
              if i.val < 101 then
                [38, 99]
              else
                [39, 100]
            else
              if i.val < 103 then
                [40, 101]
              else
                [41, 102, 103]
          else
            if i.val < 106 then
              if i.val < 105 then
                [42, 104]
              else
                [43, 105]
            else
              if i.val < 107 then
                [44, 106]
              else
                [45, 107]
      else
        if i.val < 116 then
          if i.val < 112 then
            if i.val < 110 then
              if i.val < 109 then
                [46, 108]
              else
                [47, 109]
            else
              if i.val < 111 then
                [48, 110]
              else
                [49, 111]
          else
            if i.val < 114 then
              if i.val < 113 then
                [50, 112]
              else
                [51, 113]
            else
              if i.val < 115 then
                [52, 114]
              else
                [53, 115]
        else
          if i.val < 120 then
            if i.val < 118 then
              if i.val < 117 then
                [54, 116]
              else
                [55, 117]
            else
              if i.val < 119 then
                [56, 118]
              else
                [57, 119]
          else
            if i.val < 122 then
              if i.val < 121 then
                [58, 120]
              else
                [59, 121]
            else
              if i.val < 123 then
                [60, 122]
              else
                [61, 123]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 124) :=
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

end Erdos1045.Stationary.Order124
