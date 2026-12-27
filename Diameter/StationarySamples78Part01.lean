module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter78
public import Diameter.StationaryGrid78

@[expose] public section

namespace Erdos1045.Stationary.Order78

open Grid

def localRows : Rows 78 := fun i =>
  if i.val < 39 then
    if i.val < 19 then
      if i.val < 9 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 39]
          else
            if i.val < 3 then
              [2, 40]
            else
              [3, 41]
        else
          if i.val < 6 then
            if i.val < 5 then
              [4, 42]
            else
              [5, 43]
          else
            if i.val < 7 then
              [6, 44]
            else
              if i.val < 8 then
                [7, 45]
              else
                [8, 46]
      else
        if i.val < 14 then
          if i.val < 11 then
            if i.val < 10 then
              [9, 47]
            else
              [10, 48]
          else
            if i.val < 12 then
              [11, 49]
            else
              if i.val < 13 then
                [12, 50]
              else
                [13, 51, 52]
        else
          if i.val < 16 then
            if i.val < 15 then
              [14, 53]
            else
              [15, 54]
          else
            if i.val < 17 then
              [16, 55]
            else
              if i.val < 18 then
                [17, 56]
              else
                [18, 57]
    else
      if i.val < 29 then
        if i.val < 24 then
          if i.val < 21 then
            if i.val < 20 then
              [19, 58]
            else
              [20, 59]
          else
            if i.val < 22 then
              [21, 60]
            else
              if i.val < 23 then
                [22, 61]
              else
                [23, 62]
        else
          if i.val < 26 then
            if i.val < 25 then
              [24, 63]
            else
              [25, 64]
          else
            if i.val < 27 then
              [26]
            else
              if i.val < 28 then
                [27, 65]
              else
                [28, 66]
      else
        if i.val < 34 then
          if i.val < 31 then
            if i.val < 30 then
              [29, 67]
            else
              [30, 68]
          else
            if i.val < 32 then
              [31, 69]
            else
              if i.val < 33 then
                [32, 70]
              else
                [33, 71]
        else
          if i.val < 36 then
            if i.val < 35 then
              [34, 72]
            else
              [35, 73]
          else
            if i.val < 37 then
              [36, 74]
            else
              if i.val < 38 then
                [37, 75]
              else
                [38, 76]
  else
    if i.val < 58 then
      if i.val < 48 then
        if i.val < 43 then
          if i.val < 41 then
            if i.val < 40 then
              [0, 39, 77]
            else
              [1, 40]
          else
            if i.val < 42 then
              [2, 41]
            else
              [3, 42]
        else
          if i.val < 45 then
            if i.val < 44 then
              [4, 43]
            else
              [5, 44]
          else
            if i.val < 46 then
              [6, 45]
            else
              if i.val < 47 then
                [7, 46]
              else
                [8, 47]
      else
        if i.val < 53 then
          if i.val < 50 then
            if i.val < 49 then
              [9, 48]
            else
              [10, 49]
          else
            if i.val < 51 then
              [11, 50]
            else
              if i.val < 52 then
                [12, 51]
              else
                [13]
        else
          if i.val < 55 then
            if i.val < 54 then
              [14, 52]
            else
              [15, 53]
          else
            if i.val < 56 then
              [16, 54]
            else
              if i.val < 57 then
                [17, 55]
              else
                [18, 56]
    else
      if i.val < 68 then
        if i.val < 63 then
          if i.val < 60 then
            if i.val < 59 then
              [19, 57]
            else
              [20, 58]
          else
            if i.val < 61 then
              [21, 59]
            else
              if i.val < 62 then
                [22, 60]
              else
                [23, 61]
        else
          if i.val < 65 then
            if i.val < 64 then
              [24, 62]
            else
              [25, 63]
          else
            if i.val < 66 then
              [26, 64, 65]
            else
              if i.val < 67 then
                [27, 66]
              else
                [28, 67]
      else
        if i.val < 73 then
          if i.val < 70 then
            if i.val < 69 then
              [29, 68]
            else
              [30, 69]
          else
            if i.val < 71 then
              [31, 70]
            else
              if i.val < 72 then
                [32, 71]
              else
                [33, 72]
        else
          if i.val < 75 then
            if i.val < 74 then
              [34, 73]
            else
              [35, 74]
          else
            if i.val < 76 then
              [36, 75]
            else
              if i.val < 77 then
                [37, 76]
              else
                [38, 77]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 78) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order78
