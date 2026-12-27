module

public import Diameter.MatrixRoot80Part0
public import Diameter.MatrixRoot80Part1
import Diameter.BuildAfterMatrixLoser14Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root80

open Stationary.Order80
open Secant.Order80 (priceL priceK tau delta)

theorem checked : block 0 160 = true := by
  have h160 : block 0 160 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 44) part0 part1
  exact h160

theorem negative {y : Stationary.State 80}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 40) y
      (priceL 67100672) (priceK 67100672) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame80.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root80
