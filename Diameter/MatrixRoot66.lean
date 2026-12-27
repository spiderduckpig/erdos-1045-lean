module

public import Diameter.MatrixBalancedFast
public import Diameter.MatrixFrame66
public import Diameter.MatrixRoot66Gram
public import Diameter.SecantFamily66
public import Diameter.StationaryCenter66
import Diameter.MatrixRoot64

@[expose] public section

namespace Erdos1045.SecantMatrix.Root66

open Stationary.Order66
open Secant.Order66 (family priceL priceK tau delta)

def data : Balanced.Input 33 where
  F := Frame66.values
  center := center
  family := family
  code := 4192256
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.fastEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

private theorem r0 : block 0 44 = true := by decide +kernel

private theorem r44 : block 44 18 = true := by decide +kernel

private theorem r62 : block 62 14 = true := by decide +kernel

private theorem r76 : block 76 12 = true := by decide +kernel

private theorem r88 : block 88 10 = true := by decide +kernel

private theorem r98 : block 98 9 = true := by decide +kernel

private theorem r107 : block 107 8 = true := by decide +kernel

private theorem r115 : block 115 8 = true := by decide +kernel

private theorem r123 : block 123 7 = true := by decide +kernel

private theorem r130 : block 130 2 = true := by decide +kernel

theorem checked : block 0 132 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 14) h62 r62
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 12) h76 r76
  have h98 : block 0 98 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 10) h88 r88
  have h107 : block 0 107 = true :=
    Fixed.scan_join (a := 0) (b := 98) (c := 9) h98 r98
  have h115 : block 0 115 = true :=
    Fixed.scan_join (a := 0) (b := 107) (c := 8) h107 r107
  have h123 : block 0 123 = true :=
    Fixed.scan_join (a := 0) (b := 115) (c := 8) h115 r115
  have h130 : block 0 130 = true :=
    Fixed.scan_join (a := 0) (b := 123) (c := 7) h123 r123
  have h132 : block 0 132 = true :=
    Fixed.scan_join (a := 0) (b := 130) (c := 2) h130 r130
  exact h132

theorem negative {y : Stationary.State 66}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 33) y
      (priceL 4192256) (priceK 4192256) tau delta 0.02 0.10) :=
  Balanced.scan_negative (X := data) verified Frame66.checked ready checked hy

end Erdos1045.SecantMatrix.Root66
