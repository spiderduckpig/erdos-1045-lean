module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot30Gram
public import Diameter.MatrixFrame30
public import Diameter.SecantPrices30
public import Diameter.StationaryOrder30
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily30
import Diameter.BuildGroup0359

@[expose] public section

namespace Erdos1045.SecantMatrix.Root30

open Stationary.Order30
open Secant.Order30 (tau delta)

def data : Winning 15 where
  frame := Frame30.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order30.L 992
  K := Secant.Order30.K 992
  grid := Order30Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 15 where
  F := data.frame
  center := data.center
  family := Secant.Order30.family
  code := 992
  tau := data.tau
  delta := data.delta

def packedBlock (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain packedInput.packedEntries) data.grid start count

set_option Elab.async false

private theorem packedReady : packedInput.Ready := by decide +kernel

private theorem packedMild : packedInput.Mild := by decide +kernel

private theorem r0 : packedBlock 0 20 = true := by decide +kernel

private theorem r20 : packedBlock 20 12 = true := by decide +kernel

private theorem r32 : packedBlock 32 8 = true := by decide +kernel

private theorem r40 : packedBlock 40 8 = true := by decide +kernel

private theorem r48 : packedBlock 48 6 = true := by decide +kernel

private theorem r54 : packedBlock 54 6 = true := by decide +kernel

private theorem packedChecked : packedBlock 0 60 = true := by
  have h32 : packedBlock 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h40 : packedBlock 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 8) h32 r32
  have h48 : packedBlock 0 48 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 8) h40 r40
  have h54 : packedBlock 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 48) (c := 6) h48 r48
  have h60 : packedBlock 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  exact h60

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 15) root
      (fun i j => Secant.Order30.L 992 i j) (fun i j => Secant.Order30.K 992 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order30Root.negative) Frame30.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root30
