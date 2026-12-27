module

public import Diameter.MatrixRoot100Part2
public import Diameter.MatrixRoot100Part3
import Diameter.BuildAfterStationarySelected104

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

open Stationary.Order100
open Secant.Order100 (priceL priceK tau delta)

theorem checked : block 0 200 = true := by
  have h173 : block 0 173 = true :=
    Fixed.scan_join (a := 0) (b := 142) (c := 31) first part2
  have h200 : block 0 200 = true :=
    Fixed.scan_join (a := 0) (b := 173) (c := 27) h173 part3
  exact h200

theorem negative {y : Stationary.State 100}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 50) y
      (priceL 8589803520) (priceK 8589803520) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame100.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root100
