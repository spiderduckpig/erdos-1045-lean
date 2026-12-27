module

public import Diameter.MatrixRoot112Part2
public import Diameter.MatrixRoot112Part3
import Diameter.BuildAfterSecantFinal16

@[expose] public section

namespace Erdos1045.SecantMatrix.Root112

open Stationary.Order112
open Secant.Order112 (priceL priceK tau delta)

theorem checked : block 0 224 = true := by
  have h194 : block 0 194 = true :=
    Fixed.scan_join (a := 0) (b := 158) (c := 36) first part2
  have h224 : block 0 224 = true :=
    Fixed.scan_join (a := 0) (b := 194) (c := 30) h194 part3
  exact h224

theorem negative {y : Stationary.State 112}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 56) y
      (priceL 137438429184) (priceK 137438429184) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame112.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root112
