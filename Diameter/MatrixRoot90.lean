module

public import Diameter.MatrixRoot90Part0
public import Diameter.MatrixRoot90Part1
import Diameter.BuildAfterStationarySelected94

@[expose] public section

namespace Erdos1045.SecantMatrix.Root90

open Stationary.Order90
open Secant.Order90 (priceL priceK tau delta)

theorem checked : block 0 180 = true := by
  have h180 : block 0 180 = true :=
    Fixed.scan_join (a := 0) (b := 130) (c := 50) part0 part1
  exact h180

theorem negative {y : Stationary.State 90}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 45) y
      (priceL 1073709056) (priceK 1073709056) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame90.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root90
