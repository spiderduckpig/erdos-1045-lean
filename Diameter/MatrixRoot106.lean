module

public import Diameter.MatrixRoot106Part2
public import Diameter.MatrixRoot106Part3
import Diameter.BuildAfterMatrixLoser22

@[expose] public section

namespace Erdos1045.SecantMatrix.Root106

open Stationary.Order106
open Secant.Order106 (priceL priceK tau delta)

theorem checked : block 0 212 = true := by
  have h186 : block 0 186 = true :=
    Fixed.scan_join (a := 0) (b := 153) (c := 33) first part2
  have h212 : block 0 212 = true :=
    Fixed.scan_join (a := 0) (b := 186) (c := 26) h186 part3
  exact h212

theorem negative {y : Stationary.State 106}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 53) y
      (priceL 34359476224) (priceK 34359476224) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame106.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root106
