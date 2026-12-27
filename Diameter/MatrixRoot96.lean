module

public import Diameter.MatrixRoot96Part0
public import Diameter.MatrixRoot96Part1
import Diameter.BuildAfterFiltersGap

@[expose] public section

namespace Erdos1045.SecantMatrix.Root96

open Stationary.Order96
open Secant.Order96 (priceL priceK tau delta)

theorem checked : block 0 192 = true := by
  have h192 : block 0 192 = true :=
    Fixed.scan_join (a := 0) (b := 136) (c := 56) part0 part1
  exact h192

theorem negative {y : Stationary.State 96}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 48) y
      (priceL 4294901760) (priceK 4294901760) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame96.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root96
