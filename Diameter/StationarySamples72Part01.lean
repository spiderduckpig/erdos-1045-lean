module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter72
public import Diameter.StationaryGrid72
import Diameter.BuildGroup0207

@[expose] public section

namespace Erdos1045.Stationary.Order72

open Grid

def localRows : Rows 72 := fun i =>
  if i.val < 36 then
    if i.val < 18 then
      if i.val < 9 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 36]
          else
            if i.val < 3 then
              [2, 37]
            else
              [3, 38]
        else
          if i.val < 6 then
            if i.val < 5 then
              [4, 39]
            else
              [5, 40]
          else
            if i.val < 7 then
              [6, 41]
            else
              if i.val < 8 then
                [7, 42]
              else
                [8, 43]
      else
        if i.val < 13 then
          if i.val < 11 then
            if i.val < 10 then
              [9, 44]
            else
              [10, 45]
          else
            if i.val < 12 then
              [11, 46]
            else
              [12, 47, 48]
        else
          if i.val < 15 then
            if i.val < 14 then
              [13, 49]
            else
              [14, 50]
          else
            if i.val < 16 then
              [15, 51]
            else
              if i.val < 17 then
                [16, 52]
              else
                [17, 53]
    else
      if i.val < 27 then
        if i.val < 22 then
          if i.val < 20 then
            if i.val < 19 then
              [18, 54]
            else
              [19, 55]
          else
            if i.val < 21 then
              [20, 56]
            else
              [21, 57]
        else
          if i.val < 24 then
            if i.val < 23 then
              [22, 58]
            else
              [23, 59]
          else
            if i.val < 25 then
              [24]
            else
              if i.val < 26 then
                [25, 60]
              else
                [26, 61]
      else
        if i.val < 31 then
          if i.val < 29 then
            if i.val < 28 then
              [27, 62]
            else
              [28, 63]
          else
            if i.val < 30 then
              [29, 64]
            else
              [30, 65]
        else
          if i.val < 33 then
            if i.val < 32 then
              [31, 66]
            else
              [32, 67]
          else
            if i.val < 34 then
              [33, 68]
            else
              if i.val < 35 then
                [34, 69]
              else
                [35, 70]
  else
    if i.val < 54 then
      if i.val < 45 then
        if i.val < 40 then
          if i.val < 38 then
            if i.val < 37 then
              [0, 36, 71]
            else
              [1, 37]
          else
            if i.val < 39 then
              [2, 38]
            else
              [3, 39]
        else
          if i.val < 42 then
            if i.val < 41 then
              [4, 40]
            else
              [5, 41]
          else
            if i.val < 43 then
              [6, 42]
            else
              if i.val < 44 then
                [7, 43]
              else
                [8, 44]
      else
        if i.val < 49 then
          if i.val < 47 then
            if i.val < 46 then
              [9, 45]
            else
              [10, 46]
          else
            if i.val < 48 then
              [11, 47]
            else
              [12]
        else
          if i.val < 51 then
            if i.val < 50 then
              [13, 48]
            else
              [14, 49]
          else
            if i.val < 52 then
              [15, 50]
            else
              if i.val < 53 then
                [16, 51]
              else
                [17, 52]
    else
      if i.val < 63 then
        if i.val < 58 then
          if i.val < 56 then
            if i.val < 55 then
              [18, 53]
            else
              [19, 54]
          else
            if i.val < 57 then
              [20, 55]
            else
              [21, 56]
        else
          if i.val < 60 then
            if i.val < 59 then
              [22, 57]
            else
              [23, 58]
          else
            if i.val < 61 then
              [24, 59, 60]
            else
              if i.val < 62 then
                [25, 61]
              else
                [26, 62]
      else
        if i.val < 67 then
          if i.val < 65 then
            if i.val < 64 then
              [27, 63]
            else
              [28, 64]
          else
            if i.val < 66 then
              [29, 65]
            else
              [30, 66]
        else
          if i.val < 69 then
            if i.val < 68 then
              [31, 67]
            else
              [32, 68]
          else
            if i.val < 70 then
              [33, 69]
            else
              if i.val < 71 then
                [34, 70]
              else
                [35, 71]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 72) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom0 : Segment sampleCheck 0 5 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom5 : Segment sampleCheck 5 10 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom10 : Segment sampleCheck 10 15 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom15 : Segment sampleCheck 15 20 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom20 : Segment sampleCheck 20 25 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom25 : Segment sampleCheck 25 30 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom30 : Segment sampleCheck 30 35 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom35 : Segment sampleCheck 35 40 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom40 : Segment sampleCheck 40 45 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom45 : Segment sampleCheck 45 50 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom50 : Segment sampleCheck 50 55 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom55 : Segment sampleCheck 55 60 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom60 : Segment sampleCheck 60 65 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom65 : Segment sampleCheck 65 70 :=
  Segment.checked (by decide +kernel)

end Erdos1045.Stationary.Order72
