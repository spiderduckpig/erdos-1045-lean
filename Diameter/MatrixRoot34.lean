module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame34
public import Diameter.MatrixRoot34Gram
public import Diameter.SecantFamily34
public import Diameter.StationaryOrder34
import Diameter.BuildAfterSmallCert10R12

@[expose] public section

namespace Erdos1045.SecantMatrix.Root34

open Stationary.Order34
open Secant.Order34 (family priceL priceK tau delta)

def data : Balanced.Input 17 where
  F := Frame34.values
  center := center
  family := family
  code := 1984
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

private theorem r62 : block 62 6 = true := by decide +kernel

theorem checked : block 0 68 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h68 : block 0 68 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 6) h62 r62
  exact h68

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 17) root
      (priceL 1984) (priceK 1984) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame34.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root34
