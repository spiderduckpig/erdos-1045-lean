module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame48
public import Diameter.MatrixRoot48Gram
public import Diameter.SecantFamily48
public import Diameter.StationaryCenter48

@[expose] public section

namespace Erdos1045.SecantMatrix.Root48

open Stationary.Order48
open Secant.Order48 (family priceL priceK tau delta)

def data : Balanced.Input 24 where
  F := Frame48.values
  center := center
  family := family
  code := 65280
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

private theorem r32 : block 32 11 = true := by decide +kernel

private theorem r43 : block 43 9 = true := by decide +kernel

private theorem r52 : block 52 8 = true := by decide +kernel

private theorem r60 : block 60 7 = true := by decide +kernel

private theorem r67 : block 67 7 = true := by decide +kernel

private theorem r74 : block 74 6 = true := by decide +kernel

private theorem r80 : block 80 6 = true := by decide +kernel

private theorem r86 : block 86 5 = true := by decide +kernel

private theorem r91 : block 91 5 = true := by decide +kernel

theorem checked : block 0 96 = true := by
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h43 : block 0 43 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 11) h32 r32
  have h52 : block 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 43) (c := 9) h43 r43
  have h60 : block 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 8) h52 r52
  have h67 : block 0 67 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 7) h60 r60
  have h74 : block 0 74 = true :=
    Fixed.scan_join (a := 0) (b := 67) (c := 7) h67 r67
  have h80 : block 0 80 = true :=
    Fixed.scan_join (a := 0) (b := 74) (c := 6) h74 r74
  have h86 : block 0 86 = true :=
    Fixed.scan_join (a := 0) (b := 80) (c := 6) h80 r80
  have h91 : block 0 91 = true :=
    Fixed.scan_join (a := 0) (b := 86) (c := 5) h86 r86
  have h96 : block 0 96 = true :=
    Fixed.scan_join (a := 0) (b := 91) (c := 5) h91 r91
  exact h96

theorem negative {y : Stationary.State 48}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical 24) y
      (priceL 65280) (priceK 65280) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame48.checked ready mild checked hy

end Erdos1045.SecantMatrix.Root48
