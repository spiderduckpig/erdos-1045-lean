module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame54
public import Diameter.MatrixRoot54Gram
public import Diameter.SecantFamily54
public import Diameter.StationaryCenter54
import Diameter.MatrixRoot52

@[expose] public section

namespace Erdos1045.SecantMatrix.Root54

open Stationary.Order54
open Secant.Order54 (family priceL priceK tau delta)

def data : Balanced.Input 27 where
  F := Frame54.values
  center := center
  family := family
  code := 261632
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

private theorem r98 : block 98 10 = true := by decide +kernel

theorem checked : block 0 108 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 14) h62 r62
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 12) h76 r76
  have h98 : block 0 98 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 10) h88 r88
  have h108 : block 0 108 = true :=
    Fixed.scan_join (a := 0) (b := 98) (c := 10) h98 r98
  exact h108

theorem negative {y : Stationary.State 54}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 27) y
      (priceL 261632) (priceK 261632) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame54.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root54
