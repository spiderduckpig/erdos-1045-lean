module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter52
public import Diameter.StationaryGrid52

@[expose] public section

namespace Erdos1045.Stationary.Order52

open Grid

def localRows : Rows 52 := fun i =>
  if i.val < 26 then
    if i.val < 13 then
      if i.val < 6 then
        if i.val < 3 then
          if i.val < 1 then
            [0]
          else
            if i.val < 2 then
              [1, 26]
            else
              [2, 27]
        else
          if i.val < 4 then
            [3, 28]
          else
            if i.val < 5 then
              [4, 29]
            else
              [5, 30]
      else
        if i.val < 9 then
          if i.val < 7 then
            [6, 31]
          else
            if i.val < 8 then
              [7, 32]
            else
              [8, 33]
        else
          if i.val < 11 then
            if i.val < 10 then
              [9, 34, 35]
            else
              [10, 36]
          else
            if i.val < 12 then
              [11, 37]
            else
              [12, 38]
    else
      if i.val < 19 then
        if i.val < 16 then
          if i.val < 14 then
            [13, 39]
          else
            if i.val < 15 then
              [14, 40]
            else
              [15, 41]
        else
          if i.val < 17 then
            [16, 42]
          else
            if i.val < 18 then
              [17]
            else
              [18, 43]
      else
        if i.val < 22 then
          if i.val < 20 then
            [19, 44]
          else
            if i.val < 21 then
              [20, 45]
            else
              [21, 46]
        else
          if i.val < 24 then
            if i.val < 23 then
              [22, 47]
            else
              [23, 48]
          else
            if i.val < 25 then
              [24, 49]
            else
              [25, 50]
  else
    if i.val < 39 then
      if i.val < 32 then
        if i.val < 29 then
          if i.val < 27 then
            [0, 26, 51]
          else
            if i.val < 28 then
              [1, 27]
            else
              [2, 28]
        else
          if i.val < 30 then
            [3, 29]
          else
            if i.val < 31 then
              [4, 30]
            else
              [5, 31]
      else
        if i.val < 35 then
          if i.val < 33 then
            [6, 32]
          else
            if i.val < 34 then
              [7, 33]
            else
              [8, 34]
        else
          if i.val < 37 then
            if i.val < 36 then
              [9]
            else
              [10, 35]
          else
            if i.val < 38 then
              [11, 36]
            else
              [12, 37]
    else
      if i.val < 45 then
        if i.val < 42 then
          if i.val < 40 then
            [13, 38]
          else
            if i.val < 41 then
              [14, 39]
            else
              [15, 40]
        else
          if i.val < 43 then
            [16, 41]
          else
            if i.val < 44 then
              [17, 42, 43]
            else
              [18, 44]
      else
        if i.val < 48 then
          if i.val < 46 then
            [19, 45]
          else
            if i.val < 47 then
              [20, 46]
            else
              [21, 47]
        else
          if i.val < 50 then
            if i.val < 49 then
              [22, 48]
            else
              [23, 49]
          else
            if i.val < 51 then
              [24, 50]
            else
              [25, 51]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 52) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom0 : Segment sampleCheck 0 8 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom8 : Segment sampleCheck 8 16 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom16 : Segment sampleCheck 16 24 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom24 : Segment sampleCheck 24 32 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom32 : Segment sampleCheck 32 40 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom40 : Segment sampleCheck 40 48 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom48 : Segment sampleCheck 48 56 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom56 : Segment sampleCheck 56 64 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom64 : Segment sampleCheck 64 72 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom72 : Segment sampleCheck 72 80 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom80 : Segment sampleCheck 80 88 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom88 : Segment sampleCheck 88 96 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom96 : Segment sampleCheck 96 104 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom104 : Segment sampleCheck 104 112 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom112 : Segment sampleCheck 112 120 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom120 : Segment sampleCheck 120 128 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom128 : Segment sampleCheck 128 136 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom136 : Segment sampleCheck 136 144 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom144 : Segment sampleCheck 144 152 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom152 : Segment sampleCheck 152 159 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_pulse (by decide : 52 ≤ 126) separation_checked size_checked nearby rows_checked
    (Bulk.symm 256 64 jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom8) (Grid.Segment.join checkedFrom16 (Grid.Segment.join checkedFrom24 checkedFrom32))) (Grid.Segment.join (Grid.Segment.join checkedFrom40 checkedFrom48) (Grid.Segment.join checkedFrom56 (Grid.Segment.join checkedFrom64 checkedFrom72)))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom80 checkedFrom88) (Grid.Segment.join checkedFrom96 (Grid.Segment.join checkedFrom104 checkedFrom112))) (Grid.Segment.join (Grid.Segment.join checkedFrom120 checkedFrom128) (Grid.Segment.join checkedFrom136 (Grid.Segment.join checkedFrom144 checkedFrom152)))))

end Erdos1045.Stationary.Order52
