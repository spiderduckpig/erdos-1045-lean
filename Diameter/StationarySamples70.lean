module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter70
public import Diameter.StationaryGrid70

@[expose] public section

namespace Erdos1045.Stationary.Order70

open Grid

def localRows : Rows 70 := fun i =>
  if i.val < 35 then
    if i.val < 17 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 35]
          else
            if i.val < 3 then
              [2, 36]
            else
              [3, 37]
        else
          if i.val < 6 then
            if i.val < 5 then
              [4, 38]
            else
              [5, 39]
          else
            if i.val < 7 then
              [6, 40]
            else
              [7, 41]
      else
        if i.val < 12 then
          if i.val < 10 then
            if i.val < 9 then
              [8, 42]
            else
              [9, 43]
          else
            if i.val < 11 then
              [10, 44]
            else
              [11, 45]
        else
          if i.val < 14 then
            if i.val < 13 then
              [12, 46, 47]
            else
              [13, 48]
          else
            if i.val < 15 then
              [14, 49]
            else
              if i.val < 16 then
                [15, 50]
              else
                [16, 51]
    else
      if i.val < 26 then
        if i.val < 21 then
          if i.val < 19 then
            if i.val < 18 then
              [17, 52]
            else
              [18, 53]
          else
            if i.val < 20 then
              [19, 54]
            else
              [20, 55]
        else
          if i.val < 23 then
            if i.val < 22 then
              [21, 56]
            else
              [22, 57]
          else
            if i.val < 24 then
              [23]
            else
              if i.val < 25 then
                [24, 58]
              else
                [25, 59]
      else
        if i.val < 30 then
          if i.val < 28 then
            if i.val < 27 then
              [26, 60]
            else
              [27, 61]
          else
            if i.val < 29 then
              [28, 62]
            else
              [29, 63]
        else
          if i.val < 32 then
            if i.val < 31 then
              [30, 64]
            else
              [31, 65]
          else
            if i.val < 33 then
              [32, 66]
            else
              if i.val < 34 then
                [33, 67]
              else
                [34, 68]
  else
    if i.val < 52 then
      if i.val < 43 then
        if i.val < 39 then
          if i.val < 37 then
            if i.val < 36 then
              [0, 35, 69]
            else
              [1, 36]
          else
            if i.val < 38 then
              [2, 37]
            else
              [3, 38]
        else
          if i.val < 41 then
            if i.val < 40 then
              [4, 39]
            else
              [5, 40]
          else
            if i.val < 42 then
              [6, 41]
            else
              [7, 42]
      else
        if i.val < 47 then
          if i.val < 45 then
            if i.val < 44 then
              [8, 43]
            else
              [9, 44]
          else
            if i.val < 46 then
              [10, 45]
            else
              [11, 46]
        else
          if i.val < 49 then
            if i.val < 48 then
              [12]
            else
              [13, 47]
          else
            if i.val < 50 then
              [14, 48]
            else
              if i.val < 51 then
                [15, 49]
              else
                [16, 50]
    else
      if i.val < 61 then
        if i.val < 56 then
          if i.val < 54 then
            if i.val < 53 then
              [17, 51]
            else
              [18, 52]
          else
            if i.val < 55 then
              [19, 53]
            else
              [20, 54]
        else
          if i.val < 58 then
            if i.val < 57 then
              [21, 55]
            else
              [22, 56]
          else
            if i.val < 59 then
              [23, 57, 58]
            else
              if i.val < 60 then
                [24, 59]
              else
                [25, 60]
      else
        if i.val < 65 then
          if i.val < 63 then
            if i.val < 62 then
              [26, 61]
            else
              [27, 62]
          else
            if i.val < 64 then
              [28, 63]
            else
              [29, 64]
        else
          if i.val < 67 then
            if i.val < 66 then
              [30, 65]
            else
              [31, 66]
          else
            if i.val < 68 then
              [32, 67]
            else
              if i.val < 69 then
                [33, 68]
              else
                [34, 69]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 70) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom0 : Segment sampleCheck 0 6 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom6 : Segment sampleCheck 6 12 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom12 : Segment sampleCheck 12 18 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom18 : Segment sampleCheck 18 24 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom24 : Segment sampleCheck 24 30 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom30 : Segment sampleCheck 30 36 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom36 : Segment sampleCheck 36 42 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom42 : Segment sampleCheck 42 48 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom48 : Segment sampleCheck 48 54 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom54 : Segment sampleCheck 54 60 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom60 : Segment sampleCheck 60 66 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom66 : Segment sampleCheck 66 72 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom72 : Segment sampleCheck 72 78 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom78 : Segment sampleCheck 78 84 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom84 : Segment sampleCheck 84 90 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom90 : Segment sampleCheck 90 96 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom96 : Segment sampleCheck 96 102 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom102 : Segment sampleCheck 102 108 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom108 : Segment sampleCheck 108 114 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom114 : Segment sampleCheck 114 120 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom120 : Segment sampleCheck 120 126 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom126 : Segment sampleCheck 126 132 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom132 : Segment sampleCheck 132 138 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom138 : Segment sampleCheck 138 144 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom144 : Segment sampleCheck 144 150 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom150 : Segment sampleCheck 150 156 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom156 : Segment sampleCheck 156 162 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom162 : Segment sampleCheck 162 168 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom168 : Segment sampleCheck 168 174 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom174 : Segment sampleCheck 174 180 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom180 : Segment sampleCheck 180 186 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom186 : Segment sampleCheck 186 192 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom192 : Segment sampleCheck 192 198 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom198 : Segment sampleCheck 198 204 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom204 : Segment sampleCheck 204 210 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom210 : Segment sampleCheck 210 213 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 70 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom6) (Grid.Segment.join checkedFrom12 checkedFrom18)) (Grid.Segment.join (Grid.Segment.join checkedFrom24 checkedFrom30) (Grid.Segment.join checkedFrom36 (Grid.Segment.join checkedFrom42 checkedFrom48)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom54 checkedFrom60) (Grid.Segment.join checkedFrom66 checkedFrom72)) (Grid.Segment.join (Grid.Segment.join checkedFrom78 checkedFrom84) (Grid.Segment.join checkedFrom90 (Grid.Segment.join checkedFrom96 checkedFrom102))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom108 checkedFrom114) (Grid.Segment.join checkedFrom120 checkedFrom126)) (Grid.Segment.join (Grid.Segment.join checkedFrom132 checkedFrom138) (Grid.Segment.join checkedFrom144 (Grid.Segment.join checkedFrom150 checkedFrom156)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom162 checkedFrom168) (Grid.Segment.join checkedFrom174 checkedFrom180)) (Grid.Segment.join (Grid.Segment.join checkedFrom186 checkedFrom192) (Grid.Segment.join checkedFrom198 (Grid.Segment.join checkedFrom204 checkedFrom210))))))

end Erdos1045.Stationary.Order70
