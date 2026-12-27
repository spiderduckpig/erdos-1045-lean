module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame36
public import Diameter.MatrixRoot36Gram
public import Diameter.SecantFamily36
public import Diameter.StationaryOrder36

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

private theorem r0 : block 0 24 = true := by decide +kernel

private theorem r24 : block 24 14 = true := by decide +kernel

private theorem r38 : block 38 11 = true := by decide +kernel

private theorem r49 : block 49 9 = true := by decide +kernel

private theorem r58 : block 58 8 = true := by decide +kernel

private theorem r66 : block 66 6 = true := by decide +kernel

theorem checked : block 0 72 = true := by
  have h38 : block 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 24) (c := 14) r0 r24
  have h49 : block 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 11) h38 r38
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 49) (c := 9) h49 r49
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 8) h58 r58
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 6) h66 r66
  exact h72

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 18) root
      (priceL 4032) (priceK 4032) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame36.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root36
