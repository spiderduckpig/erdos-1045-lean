module

public import Diameter.MatrixRoot104Part2
public import Diameter.MatrixRoot104Part3

@[expose] public section

namespace Erdos1045.SecantMatrix.Root104

open Stationary.Order104
open Secant.Order104 (priceL priceK tau delta)

theorem checked : block 0 208 = true := by
  have h182 : block 0 182 = true :=
    Fixed.scan_join (a := 0) (b := 148) (c := 34) first part2
  have h208 : block 0 208 = true :=
    Fixed.scan_join (a := 0) (b := 182) (c := 26) h182 part3
  exact h208

theorem negative {y : Stationary.State 104}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 52) y
      (priceL 17179738112) (priceK 17179738112) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame104.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root104
