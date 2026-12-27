module

public import Diameter.MatrixBalancedFast
public import Diameter.MatrixFrame14
public import Diameter.MatrixRoot14Gram
public import Diameter.SecantFamily14
public import Diameter.StationaryOrder14

@[expose] public section

namespace Erdos1045.SecantMatrix.Root14

open Stationary.Order14
open Secant.Order14 (family priceL priceK tau delta)

def data : Balanced.Input 7 where
  F := Frame14.values
  center := center
  family := family
  code := 28
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.fastEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

private theorem r0 : block 0 12 = true := by decide +kernel

private theorem r12 : block 12 6 = true := by decide +kernel

private theorem r18 : block 18 6 = true := by decide +kernel

private theorem r24 : block 24 4 = true := by decide +kernel

theorem checked : block 0 28 = true := by
  have h18 : block 0 18 = true :=
    Fixed.scan_join (a := 0) (b := 12) (c := 6) r0 r12
  have h24 : block 0 24 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 6) h18 r18
  have h28 : block 0 28 = true :=
    Fixed.scan_join (a := 0) (b := 24) (c := 4) h24 r24
  exact h28

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 7) root
      (priceL 28) (priceK 28) tau delta 0.02 0.10) :=
  Balanced.scan_negative (X := data) verified Frame14.checked ready checked root_mem

end Erdos1045.SecantMatrix.Root14
