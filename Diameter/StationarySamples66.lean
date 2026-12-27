module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter66
public import Diameter.StationaryGrid66

@[expose] public section

namespace Erdos1045.Stationary.Order66

open Grid

def localRows : Rows 66 := fun i =>
  if i.val < 33 then
    if i.val < 16 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 33]
          else
            if i.val < 3 then
              [2, 34]
            else
              [3, 35]
        else
          if i.val < 6 then
            if i.val < 5 then
              [4, 36]
            else
              [5, 37]
          else
            if i.val < 7 then
              [6, 38]
            else
              [7, 39]
      else
        if i.val < 12 then
          if i.val < 10 then
            if i.val < 9 then
              [8, 40]
            else
              [9, 41]
          else
            if i.val < 11 then
              [10, 42]
            else
              [11, 43, 44]
        else
          if i.val < 14 then
            if i.val < 13 then
              [12, 45]
            else
              [13, 46]
          else
            if i.val < 15 then
              [14, 47]
            else
              [15, 48]
    else
      if i.val < 24 then
        if i.val < 20 then
          if i.val < 18 then
            if i.val < 17 then
              [16, 49]
            else
              [17, 50]
          else
            if i.val < 19 then
              [18, 51]
            else
              [19, 52]
        else
          if i.val < 22 then
            if i.val < 21 then
              [20, 53]
            else
              [21, 54]
          else
            if i.val < 23 then
              [22]
            else
              [23, 55]
      else
        if i.val < 28 then
          if i.val < 26 then
            if i.val < 25 then
              [24, 56]
            else
              [25, 57]
          else
            if i.val < 27 then
              [26, 58]
            else
              [27, 59]
        else
          if i.val < 30 then
            if i.val < 29 then
              [28, 60]
            else
              [29, 61]
          else
            if i.val < 31 then
              [30, 62]
            else
              if i.val < 32 then
                [31, 63]
              else
                [32, 64]
  else
    if i.val < 49 then
      if i.val < 41 then
        if i.val < 37 then
          if i.val < 35 then
            if i.val < 34 then
              [0, 33, 65]
            else
              [1, 34]
          else
            if i.val < 36 then
              [2, 35]
            else
              [3, 36]
        else
          if i.val < 39 then
            if i.val < 38 then
              [4, 37]
            else
              [5, 38]
          else
            if i.val < 40 then
              [6, 39]
            else
              [7, 40]
      else
        if i.val < 45 then
          if i.val < 43 then
            if i.val < 42 then
              [8, 41]
            else
              [9, 42]
          else
            if i.val < 44 then
              [10, 43]
            else
              [11]
        else
          if i.val < 47 then
            if i.val < 46 then
              [12, 44]
            else
              [13, 45]
          else
            if i.val < 48 then
              [14, 46]
            else
              [15, 47]
    else
      if i.val < 57 then
        if i.val < 53 then
          if i.val < 51 then
            if i.val < 50 then
              [16, 48]
            else
              [17, 49]
          else
            if i.val < 52 then
              [18, 50]
            else
              [19, 51]
        else
          if i.val < 55 then
            if i.val < 54 then
              [20, 52]
            else
              [21, 53]
          else
            if i.val < 56 then
              [22, 54, 55]
            else
              [23, 56]
      else
        if i.val < 61 then
          if i.val < 59 then
            if i.val < 58 then
              [24, 57]
            else
              [25, 58]
          else
            if i.val < 60 then
              [26, 59]
            else
              [27, 60]
        else
          if i.val < 63 then
            if i.val < 62 then
              [28, 61]
            else
              [29, 62]
          else
            if i.val < 64 then
              [30, 63]
            else
              if i.val < 65 then
                [31, 64]
              else
                [32, 65]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 66) :=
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
theorem checkedFrom198 : Segment sampleCheck 198 201 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 66 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom6) (Grid.Segment.join checkedFrom12 checkedFrom18)) (Grid.Segment.join (Grid.Segment.join checkedFrom24 checkedFrom30) (Grid.Segment.join checkedFrom36 checkedFrom42))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom48 checkedFrom54) (Grid.Segment.join checkedFrom60 checkedFrom66)) (Grid.Segment.join (Grid.Segment.join checkedFrom72 checkedFrom78) (Grid.Segment.join checkedFrom84 (Grid.Segment.join checkedFrom90 checkedFrom96))))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom102 checkedFrom108) (Grid.Segment.join checkedFrom114 checkedFrom120)) (Grid.Segment.join (Grid.Segment.join checkedFrom126 checkedFrom132) (Grid.Segment.join checkedFrom138 checkedFrom144))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom150 checkedFrom156) (Grid.Segment.join checkedFrom162 checkedFrom168)) (Grid.Segment.join (Grid.Segment.join checkedFrom174 checkedFrom180) (Grid.Segment.join checkedFrom186 (Grid.Segment.join checkedFrom192 checkedFrom198))))))

end Erdos1045.Stationary.Order66
