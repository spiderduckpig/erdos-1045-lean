module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame44
public import Diameter.MatrixRoot44Gram
public import Diameter.SecantFamily44
public import Diameter.StationaryOrder44
import Diameter.MatrixRoot42
import Diameter.BuildAfterSmallCert10R2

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

private theorem r0 : block 0 44 = true := by decide +kernel

private theorem r44 : block 44 18 = true := by decide +kernel

private theorem r62 : block 62 14 = true := by decide +kernel

private theorem r76 : block 76 12 = true := by decide +kernel

theorem checked : block 0 88 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 14) h62 r62
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 12) h76 r76
  exact h88

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 22) root
      (priceL 16256) (priceK 16256) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame44.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root44
