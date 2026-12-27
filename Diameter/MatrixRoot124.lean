module

public import Diameter.MatrixRoot124Part2
public import Diameter.MatrixRoot124Part3
import Diameter.BuildAfterSecantSelectedRows

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

open Stationary.Order124
open Secant.Order124 (priceL priceK tau delta)

theorem checked : block 0 248 = true := by
  have h214 : block 0 214 = true :=
    Fixed.scan_join (a := 0) (b := 178) (c := 36) first part2
  have h248 : block 0 248 = true :=
    Fixed.scan_join (a := 0) (b := 214) (c := 34) h214 part3
  exact h248

theorem negative {y : Stationary.State 124}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 62) y
      (priceL 2199021158400) (priceK 2199021158400) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame124.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root124
