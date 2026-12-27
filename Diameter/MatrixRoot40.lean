module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame40
public import Diameter.MatrixRoot40Gram
public import Diameter.SecantFamily40
public import Diameter.StationaryOrder40
import Diameter.BuildGroup0339

@[expose] public section

namespace Erdos1045.SecantMatrix.Root40

open Stationary.Order40
open Secant.Order40 (family priceL priceK tau delta)

def data : Balanced.Input 20 where
  F := Frame40.values
  center := center
  family := family
  code := 8064
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

private theorem r0 : block 0 22 = true := by decide +kernel

private theorem r22 : block 22 14 = true := by decide +kernel

private theorem r36 : block 36 10 = true := by decide +kernel

private theorem r46 : block 46 8 = true := by decide +kernel

private theorem r54 : block 54 8 = true := by decide +kernel

private theorem r62 : block 62 6 = true := by decide +kernel

private theorem r68 : block 68 6 = true := by decide +kernel

private theorem r74 : block 74 6 = true := by decide +kernel

theorem checked : block 0 80 = true := by
  have h36 : block 0 36 = true :=
    Fixed.scan_join (a := 0) (b := 22) (c := 14) r0 r22
  have h46 : block 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 36) (c := 10) h36 r36
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 8) h46 r46
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 8) h54 r54
  have h68 : block 0 68 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 6) h62 r62
  have h74 : block 0 74 = true :=
    Fixed.scan_join (a := 0) (b := 68) (c := 6) h68 r68
  have h80 : block 0 80 = true :=
    Fixed.scan_join (a := 0) (b := 74) (c := 6) h74 r74
  exact h80

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 20) root
      (priceL 8064) (priceK 8064) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame40.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root40
