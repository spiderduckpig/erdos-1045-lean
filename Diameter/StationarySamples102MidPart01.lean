module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter102
public import Diameter.StationaryGrid102

@[expose] public section

namespace Erdos1045.Stationary.Order102

open Grid

def localRows : Rows 102 := fun i =>
  if i.val < 51 then
    if i.val < 25 then
      if i.val < 12 then
        if i.val < 6 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 51]
              else
                [2, 52]
          else
            if i.val < 4 then
              [3, 53]
            else
              if i.val < 5 then
                [4, 54]
              else
                [5, 55]
        else
          if i.val < 9 then
            if i.val < 7 then
              [6, 56]
            else
              if i.val < 8 then
                [7, 57]
              else
                [8, 58]
          else
            if i.val < 10 then
              [9, 59]
            else
              if i.val < 11 then
                [10, 60]
              else
                [11, 61]
      else
        if i.val < 18 then
          if i.val < 15 then
            if i.val < 13 then
              [12, 62]
            else
              if i.val < 14 then
                [13, 63]
              else
                [14, 64]
          else
            if i.val < 16 then
              [15, 65]
            else
              if i.val < 17 then
                [16, 66]
              else
                [17, 67, 68]
        else
          if i.val < 21 then
            if i.val < 19 then
              [18, 69]
            else
              if i.val < 20 then
                [19, 70]
              else
                [20, 71]
          else
            if i.val < 23 then
              if i.val < 22 then
                [21, 72]
              else
                [22, 73]
            else
              if i.val < 24 then
                [23, 74]
              else
                [24, 75]
    else
      if i.val < 38 then
        if i.val < 31 then
          if i.val < 28 then
            if i.val < 26 then
              [25, 76]
            else
              if i.val < 27 then
                [26, 77]
              else
                [27, 78]
          else
            if i.val < 29 then
              [28, 79]
            else
              if i.val < 30 then
                [29, 80]
              else
                [30, 81]
        else
          if i.val < 34 then
            if i.val < 32 then
              [31, 82]
            else
              if i.val < 33 then
                [32, 83]
              else
                [33, 84]
          else
            if i.val < 36 then
              if i.val < 35 then
                [34]
              else
                [35, 85]
            else
              if i.val < 37 then
                [36, 86]
              else
                [37, 87]
      else
        if i.val < 44 then
          if i.val < 41 then
            if i.val < 39 then
              [38, 88]
            else
              if i.val < 40 then
                [39, 89]
              else
                [40, 90]
          else
            if i.val < 42 then
              [41, 91]
            else
              if i.val < 43 then
                [42, 92]
              else
                [43, 93]
        else
          if i.val < 47 then
            if i.val < 45 then
              [44, 94]
            else
              if i.val < 46 then
                [45, 95]
              else
                [46, 96]
          else
            if i.val < 49 then
              if i.val < 48 then
                [47, 97]
              else
                [48, 98]
            else
              if i.val < 50 then
                [49, 99]
              else
                [50, 100]
  else
    if i.val < 76 then
      if i.val < 63 then
        if i.val < 57 then
          if i.val < 54 then
            if i.val < 52 then
              [0, 51, 101]
            else
              if i.val < 53 then
                [1, 52]
              else
                [2, 53]
          else
            if i.val < 55 then
              [3, 54]
            else
              if i.val < 56 then
                [4, 55]
              else
                [5, 56]
        else
          if i.val < 60 then
            if i.val < 58 then
              [6, 57]
            else
              if i.val < 59 then
                [7, 58]
              else
                [8, 59]
          else
            if i.val < 61 then
              [9, 60]
            else
              if i.val < 62 then
                [10, 61]
              else
                [11, 62]
      else
        if i.val < 69 then
          if i.val < 66 then
            if i.val < 64 then
              [12, 63]
            else
              if i.val < 65 then
                [13, 64]
              else
                [14, 65]
          else
            if i.val < 67 then
              [15, 66]
            else
              if i.val < 68 then
                [16, 67]
              else
                [17]
        else
          if i.val < 72 then
            if i.val < 70 then
              [18, 68]
            else
              if i.val < 71 then
                [19, 69]
              else
                [20, 70]
          else
            if i.val < 74 then
              if i.val < 73 then
                [21, 71]
              else
                [22, 72]
            else
              if i.val < 75 then
                [23, 73]
              else
                [24, 74]
    else
      if i.val < 89 then
        if i.val < 82 then
          if i.val < 79 then
            if i.val < 77 then
              [25, 75]
            else
              if i.val < 78 then
                [26, 76]
              else
                [27, 77]
          else
            if i.val < 80 then
              [28, 78]
            else
              if i.val < 81 then
                [29, 79]
              else
                [30, 80]
        else
          if i.val < 85 then
            if i.val < 83 then
              [31, 81]
            else
              if i.val < 84 then
                [32, 82]
              else
                [33, 83]
          else
            if i.val < 87 then
              if i.val < 86 then
                [34, 84, 85]
              else
                [35, 86]
            else
              if i.val < 88 then
                [36, 87]
              else
                [37, 88]
      else
        if i.val < 95 then
          if i.val < 92 then
            if i.val < 90 then
              [38, 89]
            else
              if i.val < 91 then
                [39, 90]
              else
                [40, 91]
          else
            if i.val < 93 then
              [41, 92]
            else
              if i.val < 94 then
                [42, 93]
              else
                [43, 94]
        else
          if i.val < 98 then
            if i.val < 96 then
              [44, 95]
            else
              if i.val < 97 then
                [45, 96]
              else
                [46, 97]
          else
            if i.val < 100 then
              if i.val < 99 then
                [47, 98]
              else
                [48, 99]
            else
              if i.val < 101 then
                [49, 100]
              else
                [50, 101]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 102) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order102
