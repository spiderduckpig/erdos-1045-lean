module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame46
public import Diameter.MatrixRoot46Gram
public import Diameter.SecantFamily46
public import Diameter.StationaryOrder46
import Diameter.BuildGroup0318

@[expose] public section

namespace Erdos1045.SecantMatrix.Root46

open Stationary.Order46
open Secant.Order46 (family priceL priceK tau delta)

def data : Balanced.Input 23 where
  F := Frame46.values
  center := center
  family := family
  code := 32512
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

private theorem r20 : block 20 14 = true := by decide +kernel

private theorem r34 : block 34 11 = true := by decide +kernel

private theorem r45 : block 45 9 = true := by decide +kernel

private theorem r54 : block 54 8 = true := by decide +kernel

private theorem r62 : block 62 6 = true := by decide +kernel

private theorem r68 : block 68 7 = true := by decide +kernel

private theorem r75 : block 75 6 = true := by decide +kernel

private theorem r81 : block 81 6 = true := by decide +kernel

private theorem r87 : block 87 5 = true := by decide +kernel

theorem checked : block 0 92 = true := by
  have h34 : block 0 34 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 14) r0 r20
  have h45 : block 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 34) (c := 11) h34 r34
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 45) (c := 9) h45 r45
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 8) h54 r54
  have h68 : block 0 68 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 6) h62 r62
  have h75 : block 0 75 = true :=
    Fixed.scan_join (a := 0) (b := 68) (c := 7) h68 r68
  have h81 : block 0 81 = true :=
    Fixed.scan_join (a := 0) (b := 75) (c := 6) h75 r75
  have h87 : block 0 87 = true :=
    Fixed.scan_join (a := 0) (b := 81) (c := 6) h81 r81
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 87) (c := 5) h87 r87
  exact h92

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 23) root
      (priceL 32512) (priceK 32512) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame46.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root46
