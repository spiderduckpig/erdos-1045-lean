module

public import Diameter.MatrixRoot72Part0
public import Diameter.MatrixRoot72Part1
import Diameter.BuildAfterSmallFour

@[expose] public section

namespace Erdos1045.SecantMatrix.Root72

open Stationary.Order72
open Secant.Order72 (priceL priceK tau delta)

theorem checked : block 0 144 = true := by
  have h144 : block 0 144 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 43) part0 part1
  exact h144

theorem negative {y : Stationary.State 72}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 36) y
      (priceL 16773120) (priceK 16773120) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame72.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root72
