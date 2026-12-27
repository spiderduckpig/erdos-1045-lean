module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame38
public import Diameter.MatrixRoot38Gram
public import Diameter.SecantFamily38
public import Diameter.StationaryOrder38
import Diameter.MatrixRoot36
import Diameter.BuildAfterMatrixRoot104Gram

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

private theorem r0 : block 0 44 = true := by decide +kernel

private theorem r44 : block 44 18 = true := by decide +kernel

private theorem r62 : block 62 14 = true := by decide +kernel

theorem checked : block 0 76 = true := by
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 18) r0 r44
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 14) h62 r62
  exact h76

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 19) root
      (priceL 4032) (priceK 4032) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame38.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root38
