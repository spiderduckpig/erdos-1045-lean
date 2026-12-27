module

public import Diameter.MatrixRoot122Part2
public import Diameter.MatrixRoot122Part3
import Diameter.BuildAfterMatrixLoser30Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root122

open Stationary.Order122
open Secant.Order122 (priceL priceK tau delta)

theorem checked : block 0 244 = true := by
  have h210 : block 0 210 = true :=
    Fixed.scan_join (a := 0) (b := 173) (c := 37) first part2
  have h244 : block 0 244 = true :=
    Fixed.scan_join (a := 0) (b := 210) (c := 34) h210 part3
  exact h244

theorem negative {y : Stationary.State 122}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 61) y
      (priceL 1099510579200) (priceK 1099510579200) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame122.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root122
