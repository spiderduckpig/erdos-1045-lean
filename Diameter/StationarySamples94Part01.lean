module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter94
public import Diameter.StationaryGrid94

@[expose] public section

namespace Erdos1045.Stationary.Order94

open Grid

def localRows : Rows 94 := fun i =>
  if i.val < 47 then
    if i.val < 23 then
      if i.val < 11 then
        if i.val < 5 then
          if i.val < 2 then
            if i.val < 1 then
              [0]
            else
              [1, 47]
          else
            if i.val < 3 then
              [2, 48]
            else
              if i.val < 4 then
                [3, 49]
              else
                [4, 50]
        else
          if i.val < 8 then
            if i.val < 6 then
              [5, 51]
            else
              if i.val < 7 then
                [6, 52]
              else
                [7, 53]
          else
            if i.val < 9 then
              [8, 54]
            else
              if i.val < 10 then
                [9, 55]
              else
                [10, 56]
      else
        if i.val < 17 then
          if i.val < 14 then
            if i.val < 12 then
              [11, 57]
            else
              if i.val < 13 then
                [12, 58]
              else
                [13, 59]
          else
            if i.val < 15 then
              [14, 60]
            else
              if i.val < 16 then
                [15, 61]
              else
                [16, 62, 63]
        else
          if i.val < 20 then
            if i.val < 18 then
              [17, 64]
            else
              if i.val < 19 then
                [18, 65]
              else
                [19, 66]
          else
            if i.val < 21 then
              [20, 67]
            else
              if i.val < 22 then
                [21, 68]
              else
                [22, 69]
    else
      if i.val < 35 then
        if i.val < 29 then
          if i.val < 26 then
            if i.val < 24 then
              [23, 70]
            else
              if i.val < 25 then
                [24, 71]
              else
                [25, 72]
          else
            if i.val < 27 then
              [26, 73]
            else
              if i.val < 28 then
                [27, 74]
              else
                [28, 75]
        else
          if i.val < 32 then
            if i.val < 30 then
              [29, 76]
            else
              if i.val < 31 then
                [30, 77]
              else
                [31]
          else
            if i.val < 33 then
              [32, 78]
            else
              if i.val < 34 then
                [33, 79]
              else
                [34, 80]
      else
        if i.val < 41 then
          if i.val < 38 then
            if i.val < 36 then
              [35, 81]
            else
              if i.val < 37 then
                [36, 82]
              else
                [37, 83]
          else
            if i.val < 39 then
              [38, 84]
            else
              if i.val < 40 then
                [39, 85]
              else
                [40, 86]
        else
          if i.val < 44 then
            if i.val < 42 then
              [41, 87]
            else
              if i.val < 43 then
                [42, 88]
              else
                [43, 89]
          else
            if i.val < 45 then
              [44, 90]
            else
              if i.val < 46 then
                [45, 91]
              else
                [46, 92]
  else
    if i.val < 70 then
      if i.val < 58 then
        if i.val < 52 then
          if i.val < 49 then
            if i.val < 48 then
              [0, 47, 93]
            else
              [1, 48]
          else
            if i.val < 50 then
              [2, 49]
            else
              if i.val < 51 then
                [3, 50]
              else
                [4, 51]
        else
          if i.val < 55 then
            if i.val < 53 then
              [5, 52]
            else
              if i.val < 54 then
                [6, 53]
              else
                [7, 54]
          else
            if i.val < 56 then
              [8, 55]
            else
              if i.val < 57 then
                [9, 56]
              else
                [10, 57]
      else
        if i.val < 64 then
          if i.val < 61 then
            if i.val < 59 then
              [11, 58]
            else
              if i.val < 60 then
                [12, 59]
              else
                [13, 60]
          else
            if i.val < 62 then
              [14, 61]
            else
              if i.val < 63 then
                [15, 62]
              else
                [16]
        else
          if i.val < 67 then
            if i.val < 65 then
              [17, 63]
            else
              if i.val < 66 then
                [18, 64]
              else
                [19, 65]
          else
            if i.val < 68 then
              [20, 66]
            else
              if i.val < 69 then
                [21, 67]
              else
                [22, 68]
    else
      if i.val < 82 then
        if i.val < 76 then
          if i.val < 73 then
            if i.val < 71 then
              [23, 69]
            else
              if i.val < 72 then
                [24, 70]
              else
                [25, 71]
          else
            if i.val < 74 then
              [26, 72]
            else
              if i.val < 75 then
                [27, 73]
              else
                [28, 74]
        else
          if i.val < 79 then
            if i.val < 77 then
              [29, 75]
            else
              if i.val < 78 then
                [30, 76]
              else
                [31, 77, 78]
          else
            if i.val < 80 then
              [32, 79]
            else
              if i.val < 81 then
                [33, 80]
              else
                [34, 81]
      else
        if i.val < 88 then
          if i.val < 85 then
            if i.val < 83 then
              [35, 82]
            else
              if i.val < 84 then
                [36, 83]
              else
                [37, 84]
          else
            if i.val < 86 then
              [38, 85]
            else
              if i.val < 87 then
                [39, 86]
              else
                [40, 87]
        else
          if i.val < 91 then
            if i.val < 89 then
              [41, 88]
            else
              if i.val < 90 then
                [42, 89]
              else
                [43, 90]
          else
            if i.val < 92 then
              [44, 91]
            else
              if i.val < 93 then
                [45, 92]
              else
                [46, 93]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 94) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order94
