module

public import Diameter.MatrixRoot58Part0
public import Diameter.MatrixRoot58Part1
import Diameter.BuildAfterBaseTrapGrid

@[expose] public section

namespace Erdos1045.SecantMatrix.Root58

open Stationary.Order58
open Secant.Order58 (priceL priceK tau delta)

theorem checked : block 0 116 = true := by
  have h116 : block 0 116 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 34) part0 part1
  exact h116

theorem negative {y : Stationary.State 58}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 29) y
      (priceL 523264) (priceK 523264) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame58.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root58
