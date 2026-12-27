module

public import Diameter.StationaryFast
public import Diameter.StationaryDelta
public import Diameter.StationaryDirections
public import Diameter.StationaryCenter98
public import Diameter.StationaryGrid98

@[expose] public section

namespace Erdos1045.Stationary.Order98

open Grid

def localRows : Rows 98 := fun i =>
  if i.val < 49 then
    if i.val < 24 then
      if i.val < 12 then
        if i.val < 6 then
          if i.val < 3 then
            if i.val < 1 then
              [0]
            else
              if i.val < 2 then
                [1, 49]
              else
                [2, 50]
          else
            if i.val < 4 then
              [3, 51]
            else
              if i.val < 5 then
                [4, 52]
              else
                [5, 53]
        else
          if i.val < 9 then
            if i.val < 7 then
              [6, 54]
            else
              if i.val < 8 then
                [7, 55]
              else
                [8, 56]
          else
            if i.val < 10 then
              [9, 57]
            else
              if i.val < 11 then
                [10, 58]
              else
                [11, 59]
      else
        if i.val < 18 then
          if i.val < 15 then
            if i.val < 13 then
              [12, 60]
            else
              if i.val < 14 then
                [13, 61]
              else
                [14, 62]
          else
            if i.val < 16 then
              [15, 63]
            else
              if i.val < 17 then
                [16, 64, 65]
              else
                [17, 66]
        else
          if i.val < 21 then
            if i.val < 19 then
              [18, 67]
            else
              if i.val < 20 then
                [19, 68]
              else
                [20, 69]
          else
            if i.val < 22 then
              [21, 70]
            else
              if i.val < 23 then
                [22, 71]
              else
                [23, 72]
    else
      if i.val < 36 then
        if i.val < 30 then
          if i.val < 27 then
            if i.val < 25 then
              [24, 73]
            else
              if i.val < 26 then
                [25, 74]
              else
                [26, 75]
          else
            if i.val < 28 then
              [27, 76]
            else
              if i.val < 29 then
                [28, 77]
              else
                [29, 78]
        else
          if i.val < 33 then
            if i.val < 31 then
              [30, 79]
            else
              if i.val < 32 then
                [31, 80]
              else
                [32, 81]
          else
            if i.val < 34 then
              [33]
            else
              if i.val < 35 then
                [34, 82]
              else
                [35, 83]
      else
        if i.val < 42 then
          if i.val < 39 then
            if i.val < 37 then
              [36, 84]
            else
              if i.val < 38 then
                [37, 85]
              else
                [38, 86]
          else
            if i.val < 40 then
              [39, 87]
            else
              if i.val < 41 then
                [40, 88]
              else
                [41, 89]
        else
          if i.val < 45 then
            if i.val < 43 then
              [42, 90]
            else
              if i.val < 44 then
                [43, 91]
              else
                [44, 92]
          else
            if i.val < 47 then
              if i.val < 46 then
                [45, 93]
              else
                [46, 94]
            else
              if i.val < 48 then
                [47, 95]
              else
                [48, 96]
  else
    if i.val < 73 then
      if i.val < 61 then
        if i.val < 55 then
          if i.val < 52 then
            if i.val < 50 then
              [0, 49, 97]
            else
              if i.val < 51 then
                [1, 50]
              else
                [2, 51]
          else
            if i.val < 53 then
              [3, 52]
            else
              if i.val < 54 then
                [4, 53]
              else
                [5, 54]
        else
          if i.val < 58 then
            if i.val < 56 then
              [6, 55]
            else
              if i.val < 57 then
                [7, 56]
              else
                [8, 57]
          else
            if i.val < 59 then
              [9, 58]
            else
              if i.val < 60 then
                [10, 59]
              else
                [11, 60]
      else
        if i.val < 67 then
          if i.val < 64 then
            if i.val < 62 then
              [12, 61]
            else
              if i.val < 63 then
                [13, 62]
              else
                [14, 63]
          else
            if i.val < 65 then
              [15, 64]
            else
              if i.val < 66 then
                [16]
              else
                [17, 65]
        else
          if i.val < 70 then
            if i.val < 68 then
              [18, 66]
            else
              if i.val < 69 then
                [19, 67]
              else
                [20, 68]
          else
            if i.val < 71 then
              [21, 69]
            else
              if i.val < 72 then
                [22, 70]
              else
                [23, 71]
    else
      if i.val < 85 then
        if i.val < 79 then
          if i.val < 76 then
            if i.val < 74 then
              [24, 72]
            else
              if i.val < 75 then
                [25, 73]
              else
                [26, 74]
          else
            if i.val < 77 then
              [27, 75]
            else
              if i.val < 78 then
                [28, 76]
              else
                [29, 77]
        else
          if i.val < 82 then
            if i.val < 80 then
              [30, 78]
            else
              if i.val < 81 then
                [31, 79]
              else
                [32, 80]
          else
            if i.val < 83 then
              [33, 81, 82]
            else
              if i.val < 84 then
                [34, 83]
              else
                [35, 84]
      else
        if i.val < 91 then
          if i.val < 88 then
            if i.val < 86 then
              [36, 85]
            else
              if i.val < 87 then
                [37, 86]
              else
                [38, 87]
          else
            if i.val < 89 then
              [39, 88]
            else
              if i.val < 90 then
                [40, 89]
              else
                [41, 90]
        else
          if i.val < 94 then
            if i.val < 92 then
              [42, 91]
            else
              if i.val < 93 then
                [43, 92]
              else
                [44, 93]
          else
            if i.val < 96 then
              if i.val < 95 then
                [45, 94]
              else
                [46, 95]
            else
              if i.val < 97 then
                [47, 96]
              else
                [48, 97]

set_option maxHeartbeats 48000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 48000000 in
theorem nearby : Nearby directions (regular 98) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 48000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  pulseColumn edges localRows directions center jgrid

end Erdos1045.Stationary.Order98
