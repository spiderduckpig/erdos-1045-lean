module

public import Diameter.MatrixRoot66Part0
public import Diameter.MatrixRoot66Part1
import Diameter.BuildAfterConvexChartPath

@[expose] public section

namespace Erdos1045.SecantMatrix.Root66

open Stationary.Order66
open Secant.Order66 (priceL priceK tau delta)

theorem checked : block 0 132 = true := by
  have h132 : block 0 132 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 40) part0 part1
  exact h132

theorem negative {y : Stationary.State 66}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 33) y
      (priceL 4192256) (priceK 4192256) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame66.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root66
