module

public import Diameter.MatrixBalancedFast
public import Diameter.MatrixFrame64
public import Diameter.MatrixRoot64Gram
public import Diameter.SecantFamily64
public import Diameter.StationaryCenter64
import Diameter.MatrixRoot62

@[expose] public section

namespace Erdos1045.SecantMatrix.Root64

open Stationary.Order64
open Secant.Order64 (family priceL priceK tau delta)

def data : Balanced.Input 32 where
  F := Frame64.values
  center := center
  family := family
  code := 2095104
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

private theorem r123 : block 123 5 = true := by decide +kernel

theorem checked : block 0 128 = true := by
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
  have h128 : block 0 128 = true :=
    Fixed.scan_join (a := 0) (b := 123) (c := 5) h123 r123
  exact h128

theorem negative {y : Stationary.State 64}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 32) y
      (priceL 2095104) (priceK 2095104) tau delta 0.02 0.10) :=
  Balanced.scan_negative (X := data) verified Frame64.checked ready checked hy

end Erdos1045.SecantMatrix.Root64
