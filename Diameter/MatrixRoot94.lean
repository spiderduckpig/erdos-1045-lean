module

public import Diameter.MatrixRoot94Part0
public import Diameter.MatrixRoot94Part1
import Diameter.BuildAfterStationarySelected98

@[expose] public section

namespace Erdos1045.SecantMatrix.Root94

open Stationary.Order94
open Secant.Order94 (priceL priceK tau delta)

theorem checked : block 0 188 = true := by
  have h188 : block 0 188 = true :=
    Fixed.scan_join (a := 0) (b := 136) (c := 52) part0 part1
  exact h188

theorem negative {y : Stationary.State 94}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 47) y
      (priceL 2147418112) (priceK 2147418112) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame94.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root94
