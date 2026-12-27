module

public import Diameter.MatrixRoot126Part2
public import Diameter.MatrixRoot126Part3
import Diameter.BuildAfterWordLowRoots

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

open Stationary.Order126
open Secant.Order126 (priceL priceK tau delta)

theorem checked : block 0 252 = true := by
  have h222 : block 0 222 = true :=
    Fixed.scan_join (a := 0) (b := 182) (c := 40) first part2
  have h252 : block 0 252 = true :=
    Fixed.scan_join (a := 0) (b := 222) (c := 30) h222 part3
  exact h252

theorem negative {y : Stationary.State 126}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 63) y
      (priceL 4398044413952) (priceK 4398044413952) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame126.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root126
