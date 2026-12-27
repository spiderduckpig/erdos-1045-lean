module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot32Gram
public import Diameter.MatrixFrame32
public import Diameter.SecantPrices32
public import Diameter.StationaryOrder32
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily32
import Diameter.BuildGroup0354

@[expose] public section

namespace Erdos1045.SecantMatrix.Root32

open Stationary.Order32
open Secant.Order32 (tau delta)

def data : Winning 16 where
  frame := Frame32.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order32.L 992
  K := Secant.Order32.K 992
  grid := Order32Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 16 where
  F := data.frame
  center := data.center
  family := Secant.Order32.family
  code := 992
  tau := data.tau
  delta := data.delta

def packedBlock (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain packedInput.packedEntries) data.grid start count

set_option Elab.async false

private theorem packedReady : packedInput.Ready := by decide +kernel

private theorem packedMild : packedInput.Mild := by decide +kernel

private theorem r0 : packedBlock 0 18 = true := by decide +kernel

private theorem r18 : packedBlock 18 12 = true := by decide +kernel

private theorem r30 : packedBlock 30 8 = true := by decide +kernel

private theorem r38 : packedBlock 38 8 = true := by decide +kernel

private theorem r46 : packedBlock 46 6 = true := by decide +kernel

private theorem r52 : packedBlock 52 6 = true := by decide +kernel

private theorem r58 : packedBlock 58 6 = true := by decide +kernel

private theorem packedChecked : packedBlock 0 64 = true := by
  have h30 : packedBlock 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 12) r0 r18
  have h38 : packedBlock 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 8) h30 r30
  have h46 : packedBlock 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 8) h38 r38
  have h52 : packedBlock 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 6) h46 r46
  have h58 : packedBlock 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 6) h52 r52
  have h64 : packedBlock 0 64 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 6) h58 r58
  exact h64

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 16) root
      (fun i j => Secant.Order32.L 992 i j) (fun i j => Secant.Order32.K 992 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order32Root.negative) Frame32.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root32
