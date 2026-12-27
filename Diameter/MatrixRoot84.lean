module

public import Diameter.MatrixRoot84Part0
public import Diameter.MatrixRoot84Part1
import Diameter.BuildAfterWordLowRegion12

@[expose] public section

namespace Erdos1045.SecantMatrix.Root84

open Stationary.Order84
open Secant.Order84 (priceL priceK tau delta)

theorem checked : block 0 168 = true := by
  have h168 : block 0 168 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 52) part0 part1
  exact h168

theorem negative {y : Stationary.State 84}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 42) y
      (priceL 268419072) (priceK 268419072) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame84.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root84
