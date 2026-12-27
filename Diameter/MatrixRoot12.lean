module

public import Diameter.MatrixBalancedFast
public import Diameter.MatrixFrame12
public import Diameter.MatrixRoot12Gram
public import Diameter.SecantFamily12
public import Diameter.StationaryOrder12

@[expose] public section

namespace Erdos1045.SecantMatrix.Root12

open Stationary.Order12
open Secant.Order12 (family priceL priceK tau delta)

def data : Balanced.Input 6 where
  F := Frame12.values
  center := center
  family := family
  code := 12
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

theorem checked : block 0 24 = true := by
  have h18 : block 0 18 = true :=
    Fixed.scan_join (a := 0) (b := 12) (c := 6) r0 r12
  have h24 : block 0 24 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 6) h18 r18
  exact h24

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 6) root
      (priceL 12) (priceK 12) tau delta 0.02 0.10) :=
  Balanced.scan_negative (X := data) verified Frame12.checked ready checked root_mem

end Erdos1045.SecantMatrix.Root12
