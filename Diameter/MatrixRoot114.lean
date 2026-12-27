module

public import Diameter.MatrixRoot114Part2
public import Diameter.MatrixRoot114Part3
import Diameter.BuildAfterSmallFull8

@[expose] public section

namespace Erdos1045.SecantMatrix.Root114

open Stationary.Order114
open Secant.Order114 (priceL priceK tau delta)

theorem checked : block 0 228 = true := by
  have h198 : block 0 198 = true :=
    Fixed.scan_join (a := 0) (b := 163) (c := 35) first part2
  have h228 : block 0 228 = true :=
    Fixed.scan_join (a := 0) (b := 198) (c := 30) h198 part3
  exact h228

theorem negative {y : Stationary.State 114}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 57) y
      (priceL 274877382656) (priceK 274877382656) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame114.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root114
