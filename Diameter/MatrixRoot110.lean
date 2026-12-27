module

public import Diameter.MatrixRoot110Part2
public import Diameter.MatrixRoot110Part3
import Diameter.BuildAfterStationarySelected114

@[expose] public section

namespace Erdos1045.SecantMatrix.Root110

open Stationary.Order110
open Secant.Order110 (priceL priceK tau delta)

theorem checked : block 0 220 = true := by
  have h190 : block 0 190 = true :=
    Fixed.scan_join (a := 0) (b := 158) (c := 32) first part2
  have h220 : block 0 220 = true :=
    Fixed.scan_join (a := 0) (b := 190) (c := 30) h190 part3
  exact h220

theorem negative {y : Stationary.State 110}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 55) y
      (priceL 68719214592) (priceK 68719214592) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame110.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root110
