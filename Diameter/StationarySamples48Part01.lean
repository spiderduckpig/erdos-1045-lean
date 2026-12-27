module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter48
public import Diameter.StationaryGrid48

@[expose] public section

namespace Erdos1045.Stationary.Order48

open Grid

def localRows : Rows 48 := fun i =>
  if i.val < 24 then
    if i.val < 12 then
      if i.val < 6 then
        if i.val < 3 then
          if i.val < 1 then
            [0]
          else
            if i.val < 2 then
              [1, 24]
            else
              [2, 25]
        else
          if i.val < 4 then
            [3, 26]
          else
            if i.val < 5 then
              [4, 27]
            else
              [5, 28]
      else
        if i.val < 9 then
          if i.val < 7 then
            [6, 29]
          else
            if i.val < 8 then
              [7, 30]
            else
              [8, 31, 32]
        else
          if i.val < 10 then
            [9, 33]
          else
            if i.val < 11 then
              [10, 34]
            else
              [11, 35]
    else
      if i.val < 18 then
        if i.val < 15 then
          if i.val < 13 then
            [12, 36]
          else
            if i.val < 14 then
              [13, 37]
            else
              [14, 38]
        else
          if i.val < 16 then
            [15, 39]
          else
            if i.val < 17 then
              [16]
            else
              [17, 40]
      else
        if i.val < 21 then
          if i.val < 19 then
            [18, 41]
          else
            if i.val < 20 then
              [19, 42]
            else
              [20, 43]
        else
          if i.val < 22 then
            [21, 44]
          else
            if i.val < 23 then
              [22, 45]
            else
              [23, 46]
  else
    if i.val < 36 then
      if i.val < 30 then
        if i.val < 27 then
          if i.val < 25 then
            [0, 24, 47]
          else
            if i.val < 26 then
              [1, 25]
            else
              [2, 26]
        else
          if i.val < 28 then
            [3, 27]
          else
            if i.val < 29 then
              [4, 28]
            else
              [5, 29]
      else
        if i.val < 33 then
          if i.val < 31 then
            [6, 30]
          else
            if i.val < 32 then
              [7, 31]
            else
              [8]
        else
          if i.val < 34 then
            [9, 32]
          else
            if i.val < 35 then
              [10, 33]
            else
              [11, 34]
    else
      if i.val < 42 then
        if i.val < 39 then
          if i.val < 37 then
            [12, 35]
          else
            if i.val < 38 then
              [13, 36]
            else
              [14, 37]
        else
          if i.val < 40 then
            [15, 38]
          else
            if i.val < 41 then
              [16, 39, 40]
            else
              [17, 41]
      else
        if i.val < 45 then
          if i.val < 43 then
            [18, 42]
          else
            if i.val < 44 then
              [19, 43]
            else
              [20, 44]
        else
          if i.val < 46 then
            [21, 45]
          else
            if i.val < 47 then
              [22, 46]
            else
              [23, 47]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 48) :=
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

end Erdos1045.Stationary.Order48
