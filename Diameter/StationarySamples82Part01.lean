module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter82
public import Diameter.StationaryGrid82

@[expose] public section

namespace Erdos1045.Stationary.Order82

open Grid

def localRows : Rows 82 := fun i =>
  if i.val < 41 then
    if i.val < 20 then
      if i.val < 10 then
        if i.val < 5 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 41]
          else
            if i.val < 3 then
              [2, 42]
            else
              if i.val < 4 then
                [3, 43]
              else
                [4, 44]
        else
          if i.val < 7 then
            if i.val < 6 then
              [5, 45]
            else
              [6, 46]
          else
            if i.val < 8 then
              [7, 47]
            else
              if i.val < 9 then
                [8, 48]
              else
                [9, 49]
      else
        if i.val < 15 then
          if i.val < 12 then
            if i.val < 11 then
              [10, 50]
            else
              [11, 51]
          else
            if i.val < 13 then
              [12, 52]
            else
              if i.val < 14 then
                [13, 53]
              else
                [14, 54, 55]
        else
          if i.val < 17 then
            if i.val < 16 then
              [15, 56]
            else
              [16, 57]
          else
            if i.val < 18 then
              [17, 58]
            else
              if i.val < 19 then
                [18, 59]
              else
                [19, 60]
    else
      if i.val < 30 then
        if i.val < 25 then
          if i.val < 22 then
            if i.val < 21 then
              [20, 61]
            else
              [21, 62]
          else
            if i.val < 23 then
              [22, 63]
            else
              if i.val < 24 then
                [23, 64]
              else
                [24, 65]
        else
          if i.val < 27 then
            if i.val < 26 then
              [25, 66]
            else
              [26, 67]
          else
            if i.val < 28 then
              [27]
            else
              if i.val < 29 then
                [28, 68]
              else
                [29, 69]
      else
        if i.val < 35 then
          if i.val < 32 then
            if i.val < 31 then
              [30, 70]
            else
              [31, 71]
          else
            if i.val < 33 then
              [32, 72]
            else
              if i.val < 34 then
                [33, 73]
              else
                [34, 74]
        else
          if i.val < 38 then
            if i.val < 36 then
              [35, 75]
            else
              if i.val < 37 then
                [36, 76]
              else
                [37, 77]
          else
            if i.val < 39 then
              [38, 78]
            else
              if i.val < 40 then
                [39, 79]
              else
                [40, 80]
  else
    if i.val < 61 then
      if i.val < 51 then
        if i.val < 46 then
          if i.val < 43 then
            if i.val < 42 then
              [0, 41, 81]
            else
              [1, 42]
          else
            if i.val < 44 then
              [2, 43]
            else
              if i.val < 45 then
                [3, 44]
              else
                [4, 45]
        else
          if i.val < 48 then
            if i.val < 47 then
              [5, 46]
            else
              [6, 47]
          else
            if i.val < 49 then
              [7, 48]
            else
              if i.val < 50 then
                [8, 49]
              else
                [9, 50]
      else
        if i.val < 56 then
          if i.val < 53 then
            if i.val < 52 then
              [10, 51]
            else
              [11, 52]
          else
            if i.val < 54 then
              [12, 53]
            else
              if i.val < 55 then
                [13, 54]
              else
                [14]
        else
          if i.val < 58 then
            if i.val < 57 then
              [15, 55]
            else
              [16, 56]
          else
            if i.val < 59 then
              [17, 57]
            else
              if i.val < 60 then
                [18, 58]
              else
                [19, 59]
    else
      if i.val < 71 then
        if i.val < 66 then
          if i.val < 63 then
            if i.val < 62 then
              [20, 60]
            else
              [21, 61]
          else
            if i.val < 64 then
              [22, 62]
            else
              if i.val < 65 then
                [23, 63]
              else
                [24, 64]
        else
          if i.val < 68 then
            if i.val < 67 then
              [25, 65]
            else
              [26, 66]
          else
            if i.val < 69 then
              [27, 67, 68]
            else
              if i.val < 70 then
                [28, 69]
              else
                [29, 70]
      else
        if i.val < 76 then
          if i.val < 73 then
            if i.val < 72 then
              [30, 71]
            else
              [31, 72]
          else
            if i.val < 74 then
              [32, 73]
            else
              if i.val < 75 then
                [33, 74]
              else
                [34, 75]
        else
          if i.val < 79 then
            if i.val < 77 then
              [35, 76]
            else
              if i.val < 78 then
                [36, 77]
              else
                [37, 78]
          else
            if i.val < 80 then
              [38, 79]
            else
              if i.val < 81 then
                [39, 80]
              else
                [40, 81]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 82) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order82
