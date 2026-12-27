module

public import Diameter.MatrixRoot62Part2
public import Diameter.MatrixRoot62Part3
import Diameter.BuildAfterWordEdgePhase

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

open Stationary.Order62
open Secant.Order62 (priceL priceK tau delta)

theorem checked : block 0 124 = true := by
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 19) first part2
  have h124 : block 0 124 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 23) h101 part3
  exact h124

theorem negative {y : Stationary.State 62}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 31) y
      (priceL 1047552) (priceK 1047552) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame62.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root62
