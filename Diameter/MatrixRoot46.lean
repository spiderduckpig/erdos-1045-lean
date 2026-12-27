module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame46
public import Diameter.MatrixRoot46Gram
public import Diameter.SecantFamily46
public import Diameter.StationaryOrder46
import Diameter.MatrixRoot44
import Diameter.BuildAfterSmallCert10R20Group0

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

private theorem r0 : block 0 44 = true := by decide +kernel

private theorem r44 : block 44 18 = true := by decide +kernel

private theorem r62 : block 62 14 = true := by decide +kernel

private theorem r76 : block 76 12 = true := by decide +kernel

private theorem r88 : block 88 4 = true := by decide +kernel

theorem checked : block 0 92 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 14) h62 r62
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 12) h76 r76
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 4) h88 r88
  exact h92

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 23) root
      (priceL 32512) (priceK 32512) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame46.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root46
