module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame52
public import Diameter.MatrixRoot52Gram
public import Diameter.SecantFamily52
public import Diameter.StationaryCenter52
import Diameter.BuildGroup0296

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

private theorem r0 : block 0 20 = true := by decide +kernel

private theorem r20 : block 20 12 = true := by decide +kernel

private theorem r32 : block 32 10 = true := by decide +kernel

private theorem r42 : block 42 8 = true := by decide +kernel

private theorem r50 : block 50 8 = true := by decide +kernel

private theorem r58 : block 58 7 = true := by decide +kernel

private theorem r65 : block 65 7 = true := by decide +kernel

private theorem r72 : block 72 6 = true := by decide +kernel

private theorem r78 : block 78 6 = true := by decide +kernel

private theorem r84 : block 84 5 = true := by decide +kernel

private theorem r89 : block 89 5 = true := by decide +kernel

private theorem r94 : block 94 5 = true := by decide +kernel

private theorem r99 : block 99 5 = true := by decide +kernel

theorem checked : block 0 104 = true := by
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 10) h32 r32
  have h50 : block 0 50 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 8) h42 r42
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 50) (c := 8) h50 r50
  have h65 : block 0 65 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 7) h58 r58
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 65) (c := 7) h65 r65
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
  exact h104

theorem negative {y : Stationary.State 52}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 26) y
      (priceL 130560) (priceK 130560) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame52.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root52
