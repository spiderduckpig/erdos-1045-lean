module

public import Diameter.MatrixRoot82Part0
public import Diameter.MatrixRoot82Part1
import Diameter.BuildAfterStationarySelected18

@[expose] public section

namespace Erdos1045.SecantMatrix.Root82

open Stationary.Order82
open Secant.Order82 (priceL priceK tau delta)

theorem checked : block 0 164 = true := by
  have h164 : block 0 164 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 48) part0 part1
  exact h164

theorem negative {y : Stationary.State 82}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 41) y
      (priceL 134201344) (priceK 134201344) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame82.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root82
