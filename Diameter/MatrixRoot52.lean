module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame52
public import Diameter.MatrixRoot52Gram
public import Diameter.SecantFamily52
public import Diameter.StationaryCenter52
import Diameter.MatrixRoot50
import Diameter.BuildAfterMatrixRoot116Gram

@[expose] public section

namespace Erdos1045.SecantMatrix.Root52

open Stationary.Order52
open Secant.Order52 (family priceL priceK tau delta)

def data : Balanced.Input 26 where
  F := Frame52.values
  center := center
  family := family
  code := 130560
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

private theorem r0 : block 0 44 = true := by decide +kernel

private theorem r44 : block 44 18 = true := by decide +kernel

private theorem r62 : block 62 14 = true := by decide +kernel

private theorem r76 : block 76 12 = true := by decide +kernel

private theorem r88 : block 88 10 = true := by decide +kernel

private theorem r98 : block 98 6 = true := by decide +kernel

theorem checked : block 0 104 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 14) h62 r62
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 12) h76 r76
  have h98 : block 0 98 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 10) h88 r88
  have h104 : block 0 104 = true :=
    Fixed.scan_join (a := 0) (b := 98) (c := 6) h98 r98
  exact h104

theorem negative {y : Stationary.State 52}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 26) y
      (priceL 130560) (priceK 130560) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame52.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root52
