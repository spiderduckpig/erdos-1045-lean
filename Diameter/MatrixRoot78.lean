module

public import Diameter.MatrixRoot78Part0
public import Diameter.MatrixRoot78Part1
import Diameter.BuildAfterMatrixLoser12Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root78

open Stationary.Order78
open Secant.Order78 (priceL priceK tau delta)

theorem checked : block 0 156 = true := by
  have h156 : block 0 156 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 47) part0 part1
  exact h156

theorem negative {y : Stationary.State 78}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 39) y
      (priceL 67100672) (priceK 67100672) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame78.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root78
