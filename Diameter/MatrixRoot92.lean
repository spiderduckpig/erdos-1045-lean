module

public import Diameter.MatrixRoot92Part0
public import Diameter.MatrixRoot92Part1
import Diameter.BuildAfterMatrixLoser20Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root92

open Stationary.Order92
open Secant.Order92 (priceL priceK tau delta)

theorem checked : block 0 184 = true := by
  have h184 : block 0 184 = true :=
    Fixed.scan_join (a := 0) (b := 130) (c := 54) part0 part1
  exact h184

theorem negative {y : Stationary.State 92}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 46) y
      (priceL 1073709056) (priceK 1073709056) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame92.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root92
