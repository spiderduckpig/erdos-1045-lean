module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame44
public import Diameter.MatrixRoot44Gram
public import Diameter.SecantFamily44
public import Diameter.StationaryOrder44
import Diameter.BuildGroup0327

@[expose] public section

namespace Erdos1045.SecantMatrix.Root44

open Stationary.Order44
open Secant.Order44 (family priceL priceK tau delta)

def data : Balanced.Input 22 where
  F := Frame44.values
  center := center
  family := family
  code := 16256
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

private theorem r62 : block 62 7 = true := by decide +kernel

private theorem r69 : block 69 7 = true := by decide +kernel

private theorem r76 : block 76 6 = true := by decide +kernel

private theorem r82 : block 82 6 = true := by decide +kernel

theorem checked : block 0 88 = true := by
  have h34 : block 0 34 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 14) r0 r20
  have h45 : block 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 34) (c := 11) h34 r34
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 45) (c := 9) h45 r45
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 8) h54 r54
  have h69 : block 0 69 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 7) h62 r62
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 69) (c := 7) h69 r69
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 6) h76 r76
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 6) h82 r82
  exact h88

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 22) root
      (priceL 16256) (priceK 16256) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame44.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root44
