module

public import Diameter.MatrixRoot88Part0
public import Diameter.MatrixRoot88Part1
import Diameter.BuildAfterMatrixLoser18

@[expose] public section

namespace Erdos1045.SecantMatrix.Root88

open Stationary.Order88
open Secant.Order88 (priceL priceK tau delta)

theorem checked : block 0 176 = true := by
  have h176 : block 0 176 = true :=
    Fixed.scan_join (a := 0) (b := 123) (c := 53) part0 part1
  exact h176

theorem negative {y : Stationary.State 88}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 44) y
      (priceL 536838144) (priceK 536838144) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame88.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root88
