module

public import Diameter.MatrixRoot60Part0
public import Diameter.MatrixRoot60Part1
import Diameter.BuildAfterBaseGreenGrid

@[expose] public section

namespace Erdos1045.SecantMatrix.Root60

open Stationary.Order60
open Secant.Order60 (priceL priceK tau delta)

theorem checked : block 0 120 = true := by
  have h120 : block 0 120 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 38) part0 part1
  exact h120

theorem negative {y : Stationary.State 60}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 30) y
      (priceL 1047552) (priceK 1047552) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame60.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root60
