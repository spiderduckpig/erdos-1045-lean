module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot28Gram
public import Diameter.MatrixFrame28
public import Diameter.SecantPrices28
public import Diameter.StationaryOrder28
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily28

@[expose] public section

namespace Erdos1045.SecantMatrix.Root28

open Stationary.Order28
open Secant.Order28 (tau delta)

def data : Winning 14 where
  frame := Frame28.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order28.L 480
  K := Secant.Order28.K 480
  grid := Order28Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 14 where
  F := data.frame
  center := data.center
  family := Secant.Order28.family
  code := 480
  tau := data.tau
  delta := data.delta

def packedBlock (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain packedInput.packedEntries) data.grid start count

set_option Elab.async false

private theorem packedReady : packedInput.Ready := by decide +kernel

private theorem packedMild : packedInput.Mild := by decide +kernel

private theorem r0 : packedBlock 0 20 = true := by decide +kernel

private theorem r20 : packedBlock 20 12 = true := by decide +kernel

private theorem r32 : packedBlock 32 9 = true := by decide +kernel

private theorem r41 : packedBlock 41 8 = true := by decide +kernel

private theorem r49 : packedBlock 49 7 = true := by decide +kernel

private theorem packedChecked : packedBlock 0 56 = true := by
  have h32 : packedBlock 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h41 : packedBlock 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 9) h32 r32
  have h49 : packedBlock 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 41) (c := 8) h41 r41
  have h56 : packedBlock 0 56 = true :=
    Fixed.scan_join (a := 0) (b := 49) (c := 7) h49 r49
  exact h56

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 14) root
      (fun i j => Secant.Order28.L 480 i j) (fun i j => Secant.Order28.K 480 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order28Root.negative) Frame28.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root28
