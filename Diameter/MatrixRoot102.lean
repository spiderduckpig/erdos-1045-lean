module

public import Diameter.MatrixRoot102Part2
public import Diameter.MatrixRoot102Part3
import Diameter.BuildAfterMatrixLoser22Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root102

open Stationary.Order102
open Secant.Order102 (priceL priceK tau delta)

theorem checked : block 0 204 = true := by
  have h178 : block 0 178 = true :=
    Fixed.scan_join (a := 0) (b := 148) (c := 30) first part2
  have h204 : block 0 204 = true :=
    Fixed.scan_join (a := 0) (b := 178) (c := 26) h178 part3
  exact h204

theorem negative {y : Stationary.State 102}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 51) y
      (priceL 17179738112) (priceK 17179738112) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame102.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root102
