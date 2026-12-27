module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot24Gram
public import Diameter.MatrixFrame24
public import Diameter.SecantPrices24
public import Diameter.StationaryOrder24
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily24
import Diameter.BuildGroup0368

@[expose] public section

namespace Erdos1045.SecantMatrix.Root24

open Stationary.Order24
open Secant.Order24 (tau delta)

def data : Winning 12 where
  frame := Frame24.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order24.L 240
  K := Secant.Order24.K 240
  grid := Order24Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 12 where
  F := data.frame
  center := data.center
  family := Secant.Order24.family
  code := 240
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

private theorem packedChecked : packedBlock 0 48 = true := by
  have h32 : packedBlock 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h40 : packedBlock 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 8) h32 r32
  have h48 : packedBlock 0 48 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 8) h40 r40
  exact h48

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 12) root
      (fun i j => Secant.Order24.L 240 i j) (fun i j => Secant.Order24.K 240 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order24Root.negative) Frame24.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root24
