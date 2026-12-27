module

public import Diameter.MatrixRoot120Part2
public import Diameter.MatrixRoot120Part3
import Diameter.BuildGroup0430

@[expose] public section

namespace Erdos1045.SecantMatrix.Root120

open Stationary.Order120
open Secant.Order120 (priceL priceK tau delta)

theorem checked : block 0 240 = true := by
  have h210 : block 0 210 = true :=
    Fixed.scan_join (a := 0) (b := 173) (c := 37) first part2
  have h240 : block 0 240 = true :=
    Fixed.scan_join (a := 0) (b := 210) (c := 30) h210 part3
  exact h240

theorem negative {y : Stationary.State 120}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 60) y
      (priceL 1099510579200) (priceK 1099510579200) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame120.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root120
