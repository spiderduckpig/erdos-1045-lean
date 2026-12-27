module

public import Diameter.MatrixRoot118Part2
public import Diameter.MatrixRoot118Part3
import Diameter.BuildAfterMatrixLoser28Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

open Stationary.Order118
open Secant.Order118 (priceL priceK tau delta)

theorem checked : block 0 236 = true := by
  have h202 : block 0 202 = true :=
    Fixed.scan_join (a := 0) (b := 168) (c := 34) first part2
  have h236 : block 0 236 = true :=
    Fixed.scan_join (a := 0) (b := 202) (c := 34) h202 part3
  exact h236

theorem negative {y : Stationary.State 118}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 59) y
      (priceL 549754765312) (priceK 549754765312) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame118.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root118
