module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame56
public import Diameter.MatrixRoot56Gram
public import Diameter.SecantFamily56
public import Diameter.StationaryCenter56
import Diameter.BuildGroup0262

@[expose] public section

namespace Erdos1045.SecantMatrix.Root56

open Stationary.Order56
open Secant.Order56 (family priceL priceK tau delta)

def data : Balanced.Input 28 where
  F := Frame56.values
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

private theorem r0 : block 0 19 = true := by decide +kernel

private theorem r19 : block 19 13 = true := by decide +kernel

private theorem r32 : block 32 10 = true := by decide +kernel

private theorem r42 : block 42 9 = true := by decide +kernel

private theorem r51 : block 51 8 = true := by decide +kernel

private theorem r59 : block 59 7 = true := by decide +kernel

private theorem r66 : block 66 6 = true := by decide +kernel

private theorem r72 : block 72 6 = true := by decide +kernel

private theorem r78 : block 78 6 = true := by decide +kernel

private theorem r84 : block 84 5 = true := by decide +kernel

private theorem r89 : block 89 5 = true := by decide +kernel

private theorem r94 : block 94 5 = true := by decide +kernel

private theorem r99 : block 99 5 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

theorem checked : block 0 112 = true := by
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 19) (c := 13) r0 r19
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 10) h32 r32
  have h51 : block 0 51 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 9) h42 r42
  have h59 : block 0 59 = true :=
    Fixed.scan_join (a := 0) (b := 51) (c := 8) h51 r51
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 59) (c := 7) h59 r59
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 6) h66 r66
  have h78 : block 0 78 = true :=
    Fixed.scan_join (a := 0) (b := 72) (c := 6) h72 r72
  have h84 : block 0 84 = true :=
    Fixed.scan_join (a := 0) (b := 78) (c := 6) h78 r78
  have h89 : block 0 89 = true :=
    Fixed.scan_join (a := 0) (b := 84) (c := 5) h84 r84
  have h94 : block 0 94 = true :=
    Fixed.scan_join (a := 0) (b := 89) (c := 5) h89 r89
  have h99 : block 0 99 = true :=
    Fixed.scan_join (a := 0) (b := 94) (c := 5) h94 r94
  have h104 : block 0 104 = true :=
    Fixed.scan_join (a := 0) (b := 99) (c := 5) h99 r99
  have h108 : block 0 108 = true :=
    Fixed.scan_join (a := 0) (b := 104) (c := 4) h104 r104
  have h112 : block 0 112 = true :=
    Fixed.scan_join (a := 0) (b := 108) (c := 4) h108 r108
  exact h112

theorem negative {y : Stationary.State 56}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 28) y
      (priceL 261632) (priceK 261632) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame56.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root56
