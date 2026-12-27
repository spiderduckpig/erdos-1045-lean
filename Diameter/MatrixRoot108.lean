module

public import Diameter.MatrixRoot108Part2
public import Diameter.MatrixRoot108Part3
import Diameter.BuildAfterStationarySelected112

@[expose] public section

namespace Erdos1045.SecantMatrix.Root108

open Stationary.Order108
open Secant.Order108 (priceL priceK tau delta)

theorem checked : block 0 216 = true := by
  have h186 : block 0 186 = true :=
    Fixed.scan_join (a := 0) (b := 153) (c := 33) first part2
  have h216 : block 0 216 = true :=
    Fixed.scan_join (a := 0) (b := 186) (c := 30) h186 part3
  exact h216

theorem negative {y : Stationary.State 108}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 54) y
      (priceL 68719214592) (priceK 68719214592) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame108.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root108
