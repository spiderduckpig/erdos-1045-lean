module

public import Diameter.MatrixRoot70Part0
public import Diameter.MatrixRoot70Part1
import Diameter.BuildAfterBaseSmall

@[expose] public section

namespace Erdos1045.SecantMatrix.Root70

open Stationary.Order70
open Secant.Order70 (priceL priceK tau delta)

theorem checked : block 0 140 = true := by
  have h140 : block 0 140 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 39) part0 part1
  exact h140

theorem negative {y : Stationary.State 70}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 35) y
      (priceL 8384512) (priceK 8384512) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame70.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root70
