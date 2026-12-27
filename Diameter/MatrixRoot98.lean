module

public import Diameter.MatrixRoot98Part0
public import Diameter.MatrixRoot98Part1
import Diameter.BuildAfterMatrixLoser20

@[expose] public section

namespace Erdos1045.SecantMatrix.Root98

open Stationary.Order98
open Secant.Order98 (priceL priceK tau delta)

theorem checked : block 0 196 = true := by
  have h196 : block 0 196 = true :=
    Fixed.scan_join (a := 0) (b := 142) (c := 54) part0 part1
  exact h196

theorem negative {y : Stationary.State 98}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 49) y
      (priceL 4294901760) (priceK 4294901760) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame98.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root98
