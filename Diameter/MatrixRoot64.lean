module

public import Diameter.MatrixRoot64Part0
public import Diameter.MatrixRoot64Part1
import Diameter.BuildAfterMatrixJointPairs

@[expose] public section

namespace Erdos1045.SecantMatrix.Root64

open Stationary.Order64
open Secant.Order64 (priceL priceK tau delta)

theorem checked : block 0 128 = true := by
  have h128 : block 0 128 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 36) part0 part1
  exact h128

theorem negative {y : Stationary.State 64}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 32) y
      (priceL 2095104) (priceK 2095104) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame64.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root64
