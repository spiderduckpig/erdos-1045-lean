module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter76
public import Diameter.StationaryGrid76
import Diameter.BuildAfterSmallSix

@[expose] public section

namespace Erdos1045.Stationary.Order76

open Grid

def localRows : Rows 76 := fun i =>
  if i.val < 38 then
    if i.val < 19 then
      if i.val < 9 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 38]
          else
            if i.val < 3 then
              [2, 39]
            else
              [3, 40]
        else
          if i.val < 6 then
            if i.val < 5 then
              [4, 41]
            else
              [5, 42]
          else
            if i.val < 7 then
              [6, 43]
            else
              if i.val < 8 then
                [7, 44]
              else
                [8, 45]
      else
        if i.val < 14 then
          if i.val < 11 then
            if i.val < 10 then
              [9, 46]
            else
              [10, 47]
          else
            if i.val < 12 then
              [11, 48]
            else
              if i.val < 13 then
                [12, 49]
              else
                [13, 50, 51]
        else
          if i.val < 16 then
            if i.val < 15 then
              [14, 52]
            else
              [15, 53]
          else
            if i.val < 17 then
              [16, 54]
            else
              if i.val < 18 then
                [17, 55]
              else
                [18, 56]
    else
      if i.val < 28 then
        if i.val < 23 then
          if i.val < 21 then
            if i.val < 20 then
              [19, 57]
            else
              [20, 58]
          else
            if i.val < 22 then
              [21, 59]
            else
              [22, 60]
        else
          if i.val < 25 then
            if i.val < 24 then
              [23, 61]
            else
              [24, 62]
          else
            if i.val < 26 then
              [25]
            else
              if i.val < 27 then
                [26, 63]
              else
                [27, 64]
      else
        if i.val < 33 then
          if i.val < 30 then
            if i.val < 29 then
              [28, 65]
            else
              [29, 66]
          else
            if i.val < 31 then
              [30, 67]
            else
              if i.val < 32 then
                [31, 68]
              else
                [32, 69]
        else
          if i.val < 35 then
            if i.val < 34 then
              [33, 70]
            else
              [34, 71]
          else
            if i.val < 36 then
              [35, 72]
            else
              if i.val < 37 then
                [36, 73]
              else
                [37, 74]
  else
    if i.val < 57 then
      if i.val < 47 then
        if i.val < 42 then
          if i.val < 40 then
            if i.val < 39 then
              [0, 38, 75]
            else
              [1, 39]
          else
            if i.val < 41 then
              [2, 40]
            else
              [3, 41]
        else
          if i.val < 44 then
            if i.val < 43 then
              [4, 42]
            else
              [5, 43]
          else
            if i.val < 45 then
              [6, 44]
            else
              if i.val < 46 then
                [7, 45]
              else
                [8, 46]
      else
        if i.val < 52 then
          if i.val < 49 then
            if i.val < 48 then
              [9, 47]
            else
              [10, 48]
          else
            if i.val < 50 then
              [11, 49]
            else
              if i.val < 51 then
                [12, 50]
              else
                [13]
        else
          if i.val < 54 then
            if i.val < 53 then
              [14, 51]
            else
              [15, 52]
          else
            if i.val < 55 then
              [16, 53]
            else
              if i.val < 56 then
                [17, 54]
              else
                [18, 55]
    else
      if i.val < 66 then
        if i.val < 61 then
          if i.val < 59 then
            if i.val < 58 then
              [19, 56]
            else
              [20, 57]
          else
            if i.val < 60 then
              [21, 58]
            else
              [22, 59]
        else
          if i.val < 63 then
            if i.val < 62 then
              [23, 60]
            else
              [24, 61]
          else
            if i.val < 64 then
              [25, 62, 63]
            else
              if i.val < 65 then
                [26, 64]
              else
                [27, 65]
      else
        if i.val < 71 then
          if i.val < 68 then
            if i.val < 67 then
              [28, 66]
            else
              [29, 67]
          else
            if i.val < 69 then
              [30, 68]
            else
              if i.val < 70 then
                [31, 69]
              else
                [32, 70]
        else
          if i.val < 73 then
            if i.val < 72 then
              [33, 71]
            else
              [34, 72]
          else
            if i.val < 74 then
              [35, 73]
            else
              if i.val < 75 then
                [36, 74]
              else
                [37, 75]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 76) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order76
