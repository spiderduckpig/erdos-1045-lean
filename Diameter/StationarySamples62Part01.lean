module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter62
public import Diameter.StationaryGrid62
import Diameter.BuildAfterMatrixRoot70Input

@[expose] public section

namespace Erdos1045.Stationary.Order62

open Grid

def localRows : Rows 62 := fun i =>
  if i.val < 31 then
    if i.val < 15 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            [0]
          else
            if i.val < 2 then
              [1, 31]
            else
              [2, 32]
        else
          if i.val < 5 then
            if i.val < 4 then
              [3, 33]
            else
              [4, 34]
          else
            if i.val < 6 then
              [5, 35]
            else
              [6, 36]
      else
        if i.val < 11 then
          if i.val < 9 then
            if i.val < 8 then
              [7, 37]
            else
              [8, 38]
          else
            if i.val < 10 then
              [9, 39]
            else
              [10, 40, 41]
        else
          if i.val < 13 then
            if i.val < 12 then
              [11, 42]
            else
              [12, 43]
          else
            if i.val < 14 then
              [13, 44]
            else
              [14, 45]
    else
      if i.val < 23 then
        if i.val < 19 then
          if i.val < 17 then
            if i.val < 16 then
              [15, 46]
            else
              [16, 47]
          else
            if i.val < 18 then
              [17, 48]
            else
              [18, 49]
        else
          if i.val < 21 then
            if i.val < 20 then
              [19, 50]
            else
              [20, 51]
          else
            if i.val < 22 then
              [21]
            else
              [22, 52]
      else
        if i.val < 27 then
          if i.val < 25 then
            if i.val < 24 then
              [23, 53]
            else
              [24, 54]
          else
            if i.val < 26 then
              [25, 55]
            else
              [26, 56]
        else
          if i.val < 29 then
            if i.val < 28 then
              [27, 57]
            else
              [28, 58]
          else
            if i.val < 30 then
              [29, 59]
            else
              [30, 60]
  else
    if i.val < 46 then
      if i.val < 38 then
        if i.val < 34 then
          if i.val < 32 then
            [0, 31, 61]
          else
            if i.val < 33 then
              [1, 32]
            else
              [2, 33]
        else
          if i.val < 36 then
            if i.val < 35 then
              [3, 34]
            else
              [4, 35]
          else
            if i.val < 37 then
              [5, 36]
            else
              [6, 37]
      else
        if i.val < 42 then
          if i.val < 40 then
            if i.val < 39 then
              [7, 38]
            else
              [8, 39]
          else
            if i.val < 41 then
              [9, 40]
            else
              [10]
        else
          if i.val < 44 then
            if i.val < 43 then
              [11, 41]
            else
              [12, 42]
          else
            if i.val < 45 then
              [13, 43]
            else
              [14, 44]
    else
      if i.val < 54 then
        if i.val < 50 then
          if i.val < 48 then
            if i.val < 47 then
              [15, 45]
            else
              [16, 46]
          else
            if i.val < 49 then
              [17, 47]
            else
              [18, 48]
        else
          if i.val < 52 then
            if i.val < 51 then
              [19, 49]
            else
              [20, 50]
          else
            if i.val < 53 then
              [21, 51, 52]
            else
              [22, 53]
      else
        if i.val < 58 then
          if i.val < 56 then
            if i.val < 55 then
              [23, 54]
            else
              [24, 55]
          else
            if i.val < 57 then
              [25, 56]
            else
              [26, 57]
        else
          if i.val < 60 then
            if i.val < 59 then
              [27, 58]
            else
              [28, 59]
          else
            if i.val < 61 then
              [29, 60]
            else
              [30, 61]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 62) :=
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

end Erdos1045.Stationary.Order62
