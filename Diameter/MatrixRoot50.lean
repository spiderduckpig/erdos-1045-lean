module

public import Diameter.MatrixRoot50Part0
public import Diameter.MatrixRoot50Part1
import Diameter.BuildAfterFourierTangent

@[expose] public section

namespace Erdos1045.SecantMatrix.Root50

open Stationary.Order50
open Secant.Order50 (priceL priceK tau delta)

theorem checked : block 0 100 = true := by
  have h100 : block 0 100 = true :=
    Fixed.scan_join (a := 0) (b := 71) (c := 29) part0 part1
  exact h100

theorem negative {y : Stationary.State 50}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 25) y
      (priceL 65280) (priceK 65280) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame50.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root50
