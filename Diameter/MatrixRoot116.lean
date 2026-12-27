module

public import Diameter.MatrixRoot116Part2
public import Diameter.MatrixRoot116Part3
import Diameter.BuildGroup0428

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

open Stationary.Order116
open Secant.Order116 (priceL priceK tau delta)

theorem checked : block 0 232 = true := by
  have h198 : block 0 198 = true :=
    Fixed.scan_join (a := 0) (b := 163) (c := 35) first part2
  have h232 : block 0 232 = true :=
    Fixed.scan_join (a := 0) (b := 198) (c := 34) h198 part3
  exact h232

theorem negative {y : Stationary.State 116}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 58) y
      (priceL 274877382656) (priceK 274877382656) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame116.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root116
