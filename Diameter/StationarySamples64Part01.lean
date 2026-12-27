module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter64
public import Diameter.StationaryGrid64

@[expose] public section

namespace Erdos1045.Stationary.Order64

open Grid

def localRows : Rows 64 := fun i =>
  if i.val < 32 then
    if i.val < 16 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 32]
          else
            if i.val < 3 then
              [2, 33]
            else
              [3, 34]
        else
          if i.val < 6 then
            if i.val < 5 then
              [4, 35]
            else
              [5, 36]
          else
            if i.val < 7 then
              [6, 37]
            else
              [7, 38]
      else
        if i.val < 12 then
          if i.val < 10 then
            if i.val < 9 then
              [8, 39]
            else
              [9, 40]
          else
            if i.val < 11 then
              [10, 41]
            else
              [11, 42, 43]
        else
          if i.val < 14 then
            if i.val < 13 then
              [12, 44]
            else
              [13, 45]
          else
            if i.val < 15 then
              [14, 46]
            else
              [15, 47]
    else
      if i.val < 24 then
        if i.val < 20 then
          if i.val < 18 then
            if i.val < 17 then
              [16, 48]
            else
              [17, 49]
          else
            if i.val < 19 then
              [18, 50]
            else
              [19, 51]
        else
          if i.val < 22 then
            if i.val < 21 then
              [20, 52]
            else
              [21]
          else
            if i.val < 23 then
              [22, 53]
            else
              [23, 54]
      else
        if i.val < 28 then
          if i.val < 26 then
            if i.val < 25 then
              [24, 55]
            else
              [25, 56]
          else
            if i.val < 27 then
              [26, 57]
            else
              [27, 58]
        else
          if i.val < 30 then
            if i.val < 29 then
              [28, 59]
            else
              [29, 60]
          else
            if i.val < 31 then
              [30, 61]
            else
              [31, 62]
  else
    if i.val < 48 then
      if i.val < 40 then
        if i.val < 36 then
          if i.val < 34 then
            if i.val < 33 then
              [0, 32, 63]
            else
              [1, 33]
          else
            if i.val < 35 then
              [2, 34]
            else
              [3, 35]
        else
          if i.val < 38 then
            if i.val < 37 then
              [4, 36]
            else
              [5, 37]
          else
            if i.val < 39 then
              [6, 38]
            else
              [7, 39]
      else
        if i.val < 44 then
          if i.val < 42 then
            if i.val < 41 then
              [8, 40]
            else
              [9, 41]
          else
            if i.val < 43 then
              [10, 42]
            else
              [11]
        else
          if i.val < 46 then
            if i.val < 45 then
              [12, 43]
            else
              [13, 44]
          else
            if i.val < 47 then
              [14, 45]
            else
              [15, 46]
    else
      if i.val < 56 then
        if i.val < 52 then
          if i.val < 50 then
            if i.val < 49 then
              [16, 47]
            else
              [17, 48]
          else
            if i.val < 51 then
              [18, 49]
            else
              [19, 50]
        else
          if i.val < 54 then
            if i.val < 53 then
              [20, 51]
            else
              [21, 52, 53]
          else
            if i.val < 55 then
              [22, 54]
            else
              [23, 55]
      else
        if i.val < 60 then
          if i.val < 58 then
            if i.val < 57 then
              [24, 56]
            else
              [25, 57]
          else
            if i.val < 59 then
              [26, 58]
            else
              [27, 59]
        else
          if i.val < 62 then
            if i.val < 61 then
              [28, 60]
            else
              [29, 61]
          else
            if i.val < 63 then
              [30, 62]
            else
              [31, 63]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 64) :=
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

end Erdos1045.Stationary.Order64
