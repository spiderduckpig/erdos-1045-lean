module

public import Diameter.MatrixBalancedFast
public import Diameter.MatrixFrame80
public import Diameter.MatrixRoot80Gram
public import Diameter.SecantFamily80
public import Diameter.StationaryCenter80
import Diameter.MatrixRoot78

@[expose] public section

namespace Erdos1045.SecantMatrix.Root80

open Stationary.Order80
open Secant.Order80 (family priceL priceK tau delta)

def data : Balanced.Input 40 where
  F := Frame80.values
  center := center
  family := family
  code := 67100672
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

private theorem r130 : block 130 7 = true := by decide +kernel

private theorem r137 : block 137 7 = true := by decide +kernel

private theorem r144 : block 144 6 = true := by decide +kernel

private theorem r150 : block 150 6 = true := by decide +kernel

private theorem r156 : block 156 4 = true := by decide +kernel

theorem checked : block 0 160 = true := by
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
  have h137 : block 0 137 = true :=
    Fixed.scan_join (a := 0) (b := 130) (c := 7) h130 r130
  have h144 : block 0 144 = true :=
    Fixed.scan_join (a := 0) (b := 137) (c := 7) h137 r137
  have h150 : block 0 150 = true :=
    Fixed.scan_join (a := 0) (b := 144) (c := 6) h144 r144
  have h156 : block 0 156 = true :=
    Fixed.scan_join (a := 0) (b := 150) (c := 6) h150 r150
  have h160 : block 0 160 = true :=
    Fixed.scan_join (a := 0) (b := 156) (c := 4) h156 r156
  exact h160

theorem negative {y : Stationary.State 80}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 40) y
      (priceL 67100672) (priceK 67100672) tau delta 0.02 0.10) :=
  Balanced.scan_negative (X := data) verified Frame80.checked ready checked hy

end Erdos1045.SecantMatrix.Root80
