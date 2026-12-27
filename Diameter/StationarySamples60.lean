module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter60
public import Diameter.StationaryGrid60

@[expose] public section

namespace Erdos1045.Stationary.Order60

open Grid

def localRows : Rows 60 := fun i =>
  if i.val < 30 then
    if i.val < 15 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            [0]
          else
            if i.val < 2 then
              [1, 30]
            else
              [2, 31]
        else
          if i.val < 5 then
            if i.val < 4 then
              [3, 32]
            else
              [4, 33]
          else
            if i.val < 6 then
              [5, 34]
            else
              [6, 35]
      else
        if i.val < 11 then
          if i.val < 9 then
            if i.val < 8 then
              [7, 36]
            else
              [8, 37]
          else
            if i.val < 10 then
              [9, 38]
            else
              [10, 39, 40]
        else
          if i.val < 13 then
            if i.val < 12 then
              [11, 41]
            else
              [12, 42]
          else
            if i.val < 14 then
              [13, 43]
            else
              [14, 44]
    else
      if i.val < 22 then
        if i.val < 18 then
          if i.val < 16 then
            [15, 45]
          else
            if i.val < 17 then
              [16, 46]
            else
              [17, 47]
        else
          if i.val < 20 then
            if i.val < 19 then
              [18, 48]
            else
              [19, 49]
          else
            if i.val < 21 then
              [20]
            else
              [21, 50]
      else
        if i.val < 26 then
          if i.val < 24 then
            if i.val < 23 then
              [22, 51]
            else
              [23, 52]
          else
            if i.val < 25 then
              [24, 53]
            else
              [25, 54]
        else
          if i.val < 28 then
            if i.val < 27 then
              [26, 55]
            else
              [27, 56]
          else
            if i.val < 29 then
              [28, 57]
            else
              [29, 58]
  else
    if i.val < 45 then
      if i.val < 37 then
        if i.val < 33 then
          if i.val < 31 then
            [0, 30, 59]
          else
            if i.val < 32 then
              [1, 31]
            else
              [2, 32]
        else
          if i.val < 35 then
            if i.val < 34 then
              [3, 33]
            else
              [4, 34]
          else
            if i.val < 36 then
              [5, 35]
            else
              [6, 36]
      else
        if i.val < 41 then
          if i.val < 39 then
            if i.val < 38 then
              [7, 37]
            else
              [8, 38]
          else
            if i.val < 40 then
              [9, 39]
            else
              [10]
        else
          if i.val < 43 then
            if i.val < 42 then
              [11, 40]
            else
              [12, 41]
          else
            if i.val < 44 then
              [13, 42]
            else
              [14, 43]
    else
      if i.val < 52 then
        if i.val < 48 then
          if i.val < 46 then
            [15, 44]
          else
            if i.val < 47 then
              [16, 45]
            else
              [17, 46]
        else
          if i.val < 50 then
            if i.val < 49 then
              [18, 47]
            else
              [19, 48]
          else
            if i.val < 51 then
              [20, 49, 50]
            else
              [21, 51]
      else
        if i.val < 56 then
          if i.val < 54 then
            if i.val < 53 then
              [22, 52]
            else
              [23, 53]
          else
            if i.val < 55 then
              [24, 54]
            else
              [25, 55]
        else
          if i.val < 58 then
            if i.val < 57 then
              [26, 56]
            else
              [27, 57]
          else
            if i.val < 59 then
              [28, 58]
            else
              [29, 59]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 60) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom0 : Segment sampleCheck 0 7 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom7 : Segment sampleCheck 7 14 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom14 : Segment sampleCheck 14 21 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom21 : Segment sampleCheck 21 28 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom28 : Segment sampleCheck 28 35 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom35 : Segment sampleCheck 35 42 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom42 : Segment sampleCheck 42 49 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom49 : Segment sampleCheck 49 56 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom56 : Segment sampleCheck 56 63 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom63 : Segment sampleCheck 63 70 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom70 : Segment sampleCheck 70 77 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom77 : Segment sampleCheck 77 84 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom84 : Segment sampleCheck 84 91 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom91 : Segment sampleCheck 91 98 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom98 : Segment sampleCheck 98 105 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom105 : Segment sampleCheck 105 112 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom112 : Segment sampleCheck 112 119 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom119 : Segment sampleCheck 119 126 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom126 : Segment sampleCheck 126 133 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom133 : Segment sampleCheck 133 140 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom140 : Segment sampleCheck 140 147 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom147 : Segment sampleCheck 147 154 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom154 : Segment sampleCheck 154 161 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom161 : Segment sampleCheck 161 168 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom168 : Segment sampleCheck 168 175 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom175 : Segment sampleCheck 175 182 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom182 : Segment sampleCheck 182 183 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 60 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 65 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom7 checkedFrom14)) (Grid.Segment.join checkedFrom21 (Grid.Segment.join checkedFrom28 checkedFrom35))) (Grid.Segment.join (Grid.Segment.join checkedFrom42 (Grid.Segment.join checkedFrom49 checkedFrom56)) (Grid.Segment.join (Grid.Segment.join checkedFrom63 checkedFrom70) (Grid.Segment.join checkedFrom77 checkedFrom84)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom91 (Grid.Segment.join checkedFrom98 checkedFrom105)) (Grid.Segment.join (Grid.Segment.join checkedFrom112 checkedFrom119) (Grid.Segment.join checkedFrom126 checkedFrom133))) (Grid.Segment.join (Grid.Segment.join checkedFrom140 (Grid.Segment.join checkedFrom147 checkedFrom154)) (Grid.Segment.join (Grid.Segment.join checkedFrom161 checkedFrom168) (Grid.Segment.join checkedFrom175 checkedFrom182)))))

end Erdos1045.Stationary.Order60
