module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame38
public import Diameter.MatrixRoot38Gram
public import Diameter.SecantFamily38
public import Diameter.StationaryOrder38

@[expose] public section

namespace Erdos1045.SecantMatrix.Root38

open Stationary.Order38
open Secant.Order38 (family priceL priceK tau delta)

def data : Balanced.Input 19 where
  F := Frame38.values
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

private theorem r0 : block 0 22 = true := by decide +kernel

private theorem r22 : block 22 14 = true := by decide +kernel

private theorem r36 : block 36 10 = true := by decide +kernel

private theorem r46 : block 46 8 = true := by decide +kernel

private theorem r54 : block 54 8 = true := by decide +kernel

private theorem r62 : block 62 7 = true := by decide +kernel

private theorem r69 : block 69 7 = true := by decide +kernel

theorem checked : block 0 76 = true := by
  have h36 : block 0 36 = true :=
    Fixed.scan_join (a := 0) (b := 22) (c := 14) r0 r22
  have h46 : block 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 36) (c := 10) h36 r36
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 8) h46 r46
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 8) h54 r54
  have h69 : block 0 69 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 7) h62 r62
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 69) (c := 7) h69 r69
  exact h76

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 19) root
      (priceL 4032) (priceK 4032) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame38.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root38
