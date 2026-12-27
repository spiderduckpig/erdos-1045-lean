module

public import Diameter.MatrixRoot76Part0
public import Diameter.MatrixRoot76Part1
import Diameter.BuildAfterStationarySelected34

@[expose] public section

namespace Erdos1045.SecantMatrix.Root76

open Stationary.Order76
open Secant.Order76 (priceL priceK tau delta)

theorem checked : block 0 152 = true := by
  have h152 : block 0 152 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 43) part0 part1
  exact h152

theorem negative {y : Stationary.State 76}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 38) y
      (priceL 33546240) (priceK 33546240) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame76.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root76
