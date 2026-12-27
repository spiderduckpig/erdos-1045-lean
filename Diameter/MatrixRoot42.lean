module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame42
public import Diameter.MatrixRoot42Gram
public import Diameter.SecantFamily42
public import Diameter.StationaryOrder42
import Diameter.BuildGroup0313

@[expose] public section

namespace Erdos1045.SecantMatrix.Root42

open Stationary.Order42
open Secant.Order42 (family priceL priceK tau delta)

def data : Balanced.Input 21 where
  F := Frame42.values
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

private theorem r20 : block 20 12 = true := by decide +kernel

private theorem r32 : block 32 10 = true := by decide +kernel

private theorem r42 : block 42 8 = true := by decide +kernel

private theorem r50 : block 50 8 = true := by decide +kernel

private theorem r58 : block 58 8 = true := by decide +kernel

private theorem r66 : block 66 6 = true := by decide +kernel

private theorem r72 : block 72 6 = true := by decide +kernel

private theorem r78 : block 78 6 = true := by decide +kernel

theorem checked : block 0 84 = true := by
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 10) h32 r32
  have h50 : block 0 50 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 8) h42 r42
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 50) (c := 8) h50 r50
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 8) h58 r58
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 6) h66 r66
  have h78 : block 0 78 = true :=
    Fixed.scan_join (a := 0) (b := 72) (c := 6) h72 r72
  have h84 : block 0 84 = true :=
    Fixed.scan_join (a := 0) (b := 78) (c := 6) h78 r78
  exact h84

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 21) root
      (priceL 16256) (priceK 16256) tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := data) verified Frame42.checked ready mild checked root_mem

end Erdos1045.SecantMatrix.Root42
