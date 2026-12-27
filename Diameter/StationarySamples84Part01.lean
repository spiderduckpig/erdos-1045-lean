module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter84
public import Diameter.StationaryGrid84
import Diameter.BuildGroup0092

@[expose] public section

namespace Erdos1045.Stationary.Order84

open Grid

def localRows : Rows 84 := fun i =>
  if i.val < 42 then
    if i.val < 21 then
      if i.val < 10 then
        if i.val < 5 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 42]
          else
            if i.val < 3 then
              [2, 43]
            else
              if i.val < 4 then
                [3, 44]
              else
                [4, 45]
        else
          if i.val < 7 then
            if i.val < 6 then
              [5, 46]
            else
              [6, 47]
          else
            if i.val < 8 then
              [7, 48]
            else
              if i.val < 9 then
                [8, 49]
              else
                [9, 50]
      else
        if i.val < 15 then
          if i.val < 12 then
            if i.val < 11 then
              [10, 51]
            else
              [11, 52]
          else
            if i.val < 13 then
              [12, 53]
            else
              if i.val < 14 then
                [13, 54]
              else
                [14, 55, 56]
        else
          if i.val < 18 then
            if i.val < 16 then
              [15, 57]
            else
              if i.val < 17 then
                [16, 58]
              else
                [17, 59]
          else
            if i.val < 19 then
              [18, 60]
            else
              if i.val < 20 then
                [19, 61]
              else
                [20, 62]
    else
      if i.val < 31 then
        if i.val < 26 then
          if i.val < 23 then
            if i.val < 22 then
              [21, 63]
            else
              [22, 64]
          else
            if i.val < 24 then
              [23, 65]
            else
              if i.val < 25 then
                [24, 66]
              else
                [25, 67]
        else
          if i.val < 28 then
            if i.val < 27 then
              [26, 68]
            else
              [27, 69]
          else
            if i.val < 29 then
              [28]
            else
              if i.val < 30 then
                [29, 70]
              else
                [30, 71]
      else
        if i.val < 36 then
          if i.val < 33 then
            if i.val < 32 then
              [31, 72]
            else
              [32, 73]
          else
            if i.val < 34 then
              [33, 74]
            else
              if i.val < 35 then
                [34, 75]
              else
                [35, 76]
        else
          if i.val < 39 then
            if i.val < 37 then
              [36, 77]
            else
              if i.val < 38 then
                [37, 78]
              else
                [38, 79]
          else
            if i.val < 40 then
              [39, 80]
            else
              if i.val < 41 then
                [40, 81]
              else
                [41, 82]
  else
    if i.val < 63 then
      if i.val < 52 then
        if i.val < 47 then
          if i.val < 44 then
            if i.val < 43 then
              [0, 42, 83]
            else
              [1, 43]
          else
            if i.val < 45 then
              [2, 44]
            else
              if i.val < 46 then
                [3, 45]
              else
                [4, 46]
        else
          if i.val < 49 then
            if i.val < 48 then
              [5, 47]
            else
              [6, 48]
          else
            if i.val < 50 then
              [7, 49]
            else
              if i.val < 51 then
                [8, 50]
              else
                [9, 51]
      else
        if i.val < 57 then
          if i.val < 54 then
            if i.val < 53 then
              [10, 52]
            else
              [11, 53]
          else
            if i.val < 55 then
              [12, 54]
            else
              if i.val < 56 then
                [13, 55]
              else
                [14]
        else
          if i.val < 60 then
            if i.val < 58 then
              [15, 56]
            else
              if i.val < 59 then
                [16, 57]
              else
                [17, 58]
          else
            if i.val < 61 then
              [18, 59]
            else
              if i.val < 62 then
                [19, 60]
              else
                [20, 61]
    else
      if i.val < 73 then
        if i.val < 68 then
          if i.val < 65 then
            if i.val < 64 then
              [21, 62]
            else
              [22, 63]
          else
            if i.val < 66 then
              [23, 64]
            else
              if i.val < 67 then
                [24, 65]
              else
                [25, 66]
        else
          if i.val < 70 then
            if i.val < 69 then
              [26, 67]
            else
              [27, 68]
          else
            if i.val < 71 then
              [28, 69, 70]
            else
              if i.val < 72 then
                [29, 71]
              else
                [30, 72]
      else
        if i.val < 78 then
          if i.val < 75 then
            if i.val < 74 then
              [31, 73]
            else
              [32, 74]
          else
            if i.val < 76 then
              [33, 75]
            else
              if i.val < 77 then
                [34, 76]
              else
                [35, 77]
        else
          if i.val < 81 then
            if i.val < 79 then
              [36, 78]
            else
              if i.val < 80 then
                [37, 79]
              else
                [38, 80]
          else
            if i.val < 82 then
              [39, 81]
            else
              if i.val < 83 then
                [40, 82]
              else
                [41, 83]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 84) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order84
