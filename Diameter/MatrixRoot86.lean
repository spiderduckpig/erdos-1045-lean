module

public import Diameter.MatrixRoot86Part0
public import Diameter.MatrixRoot86Part1
import Diameter.BuildAfterStationarySelected86

@[expose] public section

namespace Erdos1045.SecantMatrix.Root86

open Stationary.Order86
open Secant.Order86 (priceL priceK tau delta)

theorem checked : block 0 172 = true := by
  have h172 : block 0 172 = true :=
    Fixed.scan_join (a := 0) (b := 123) (c := 49) part0 part1
  exact h172

theorem negative {y : Stationary.State 86}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 43) y
      (priceL 268419072) (priceK 268419072) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame86.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root86
