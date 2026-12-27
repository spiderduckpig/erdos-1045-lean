module

public import Diameter.MatrixRoot74Part0
public import Diameter.MatrixRoot74Part1
import Diameter.BuildAfterConeMediumFacts

@[expose] public section

namespace Erdos1045.SecantMatrix.Root74

open Stationary.Order74
open Secant.Order74 (priceL priceK tau delta)

theorem checked : block 0 148 = true := by
  have h148 : block 0 148 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 47) part0 part1
  exact h148

theorem negative {y : Stationary.State 74}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 37) y
      (priceL 16773120) (priceK 16773120) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame74.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root74
