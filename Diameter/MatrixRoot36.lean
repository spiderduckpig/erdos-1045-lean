module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame36
public import Diameter.MatrixRoot36Gram
public import Diameter.SecantFamily36
public import Diameter.StationaryOrder36
import Diameter.MatrixRoot34
import Diameter.BuildAfterSmallCert10R13Group2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root36

open Stationary.Order36
open Secant.Order36 (family priceL priceK tau delta)

def data : Balanced.Input 18 where
  F := Frame36.values
  center := center
  family := family
  code := 4032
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

private theorem r62 : block 62 10 = true := by decide +kernel

theorem checked : block 0 72 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 10) h62 r62
  exact h72

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 18) root
      (priceL 4032) (priceK 4032) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame36.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root36
