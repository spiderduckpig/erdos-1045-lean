module

public import Diameter.MatrixRoot68Part0
public import Diameter.MatrixRoot68Part1
import Diameter.BuildAfterTailCurveFinal

@[expose] public section

namespace Erdos1045.SecantMatrix.Root68

open Stationary.Order68
open Secant.Order68 (priceL priceK tau delta)

theorem checked : block 0 136 = true := by
  have h136 : block 0 136 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 44) part0 part1
  exact h136

theorem negative {y : Stationary.State 68}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 34) y
      (priceL 4192256) (priceK 4192256) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame68.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root68
