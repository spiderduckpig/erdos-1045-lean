module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter92
public import Diameter.StationaryGrid92

@[expose] public section

namespace Erdos1045.Stationary.Order92

open Grid

def localRows : Rows 92 := fun i =>
  if i.val < 46 then
    if i.val < 23 then
      if i.val < 11 then
        if i.val < 5 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 46]
          else
            if i.val < 3 then
              [2, 47]
            else
              if i.val < 4 then
                [3, 48]
              else
                [4, 49]
        else
          if i.val < 8 then
            if i.val < 6 then
              [5, 50]
            else
              if i.val < 7 then
                [6, 51]
              else
                [7, 52]
          else
            if i.val < 9 then
              [8, 53]
            else
              if i.val < 10 then
                [9, 54]
              else
                [10, 55]
      else
        if i.val < 17 then
          if i.val < 14 then
            if i.val < 12 then
              [11, 56]
            else
              if i.val < 13 then
                [12, 57]
              else
                [13, 58]
          else
            if i.val < 15 then
              [14, 59]
            else
              if i.val < 16 then
                [15, 60, 61]
              else
                [16, 62]
        else
          if i.val < 20 then
            if i.val < 18 then
              [17, 63]
            else
              if i.val < 19 then
                [18, 64]
              else
                [19, 65]
          else
            if i.val < 21 then
              [20, 66]
            else
              if i.val < 22 then
                [21, 67]
              else
                [22, 68]
    else
      if i.val < 34 then
        if i.val < 28 then
          if i.val < 25 then
            if i.val < 24 then
              [23, 69]
            else
              [24, 70]
          else
            if i.val < 26 then
              [25, 71]
            else
              if i.val < 27 then
                [26, 72]
              else
                [27, 73]
        else
          if i.val < 31 then
            if i.val < 29 then
              [28, 74]
            else
              if i.val < 30 then
                [29, 75]
              else
                [30, 76]
          else
            if i.val < 32 then
              [31]
            else
              if i.val < 33 then
                [32, 77]
              else
                [33, 78]
      else
        if i.val < 40 then
          if i.val < 37 then
            if i.val < 35 then
              [34, 79]
            else
              if i.val < 36 then
                [35, 80]
              else
                [36, 81]
          else
            if i.val < 38 then
              [37, 82]
            else
              if i.val < 39 then
                [38, 83]
              else
                [39, 84]
        else
          if i.val < 43 then
            if i.val < 41 then
              [40, 85]
            else
              if i.val < 42 then
                [41, 86]
              else
                [42, 87]
          else
            if i.val < 44 then
              [43, 88]
            else
              if i.val < 45 then
                [44, 89]
              else
                [45, 90]
  else
    if i.val < 69 then
      if i.val < 57 then
        if i.val < 51 then
          if i.val < 48 then
            if i.val < 47 then
              [0, 46, 91]
            else
              [1, 47]
          else
            if i.val < 49 then
              [2, 48]
            else
              if i.val < 50 then
                [3, 49]
              else
                [4, 50]
        else
          if i.val < 54 then
            if i.val < 52 then
              [5, 51]
            else
              if i.val < 53 then
                [6, 52]
              else
                [7, 53]
          else
            if i.val < 55 then
              [8, 54]
            else
              if i.val < 56 then
                [9, 55]
              else
                [10, 56]
      else
        if i.val < 63 then
          if i.val < 60 then
            if i.val < 58 then
              [11, 57]
            else
              if i.val < 59 then
                [12, 58]
              else
                [13, 59]
          else
            if i.val < 61 then
              [14, 60]
            else
              if i.val < 62 then
                [15]
              else
                [16, 61]
        else
          if i.val < 66 then
            if i.val < 64 then
              [17, 62]
            else
              if i.val < 65 then
                [18, 63]
              else
                [19, 64]
          else
            if i.val < 67 then
              [20, 65]
            else
              if i.val < 68 then
                [21, 66]
              else
                [22, 67]
    else
      if i.val < 80 then
        if i.val < 74 then
          if i.val < 71 then
            if i.val < 70 then
              [23, 68]
            else
              [24, 69]
          else
            if i.val < 72 then
              [25, 70]
            else
              if i.val < 73 then
                [26, 71]
              else
                [27, 72]
        else
          if i.val < 77 then
            if i.val < 75 then
              [28, 73]
            else
              if i.val < 76 then
                [29, 74]
              else
                [30, 75]
          else
            if i.val < 78 then
              [31, 76, 77]
            else
              if i.val < 79 then
                [32, 78]
              else
                [33, 79]
      else
        if i.val < 86 then
          if i.val < 83 then
            if i.val < 81 then
              [34, 80]
            else
              if i.val < 82 then
                [35, 81]
              else
                [36, 82]
          else
            if i.val < 84 then
              [37, 83]
            else
              if i.val < 85 then
                [38, 84]
              else
                [39, 85]
        else
          if i.val < 89 then
            if i.val < 87 then
              [40, 86]
            else
              if i.val < 88 then
                [41, 87]
              else
                [42, 88]
          else
            if i.val < 90 then
              [43, 89]
            else
              if i.val < 91 then
                [44, 90]
              else
                [45, 91]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 92) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order92
