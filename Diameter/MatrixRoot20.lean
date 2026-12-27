module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot20Gram
public import Diameter.MatrixFrame20
public import Diameter.SecantPrices20
public import Diameter.StationaryOrder20
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily20

@[expose] public section

namespace Erdos1045.SecantMatrix.Root20

open Stationary.Order20
open Secant.Order20 (tau delta)

def data : Winning 10 where
  frame := Frame20.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order20.L 56
  K := Secant.Order20.K 56
  grid := Order20Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 10 where
  F := data.frame
  center := data.center
  family := Secant.Order20.family
  code := 56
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

private theorem packedChecked : packedBlock 0 40 = true := by
  have h32 : packedBlock 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h40 : packedBlock 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 8) h32 r32
  exact h40

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 10) root
      (fun i j => Secant.Order20.L 56 i j) (fun i j => Secant.Order20.K 56 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order20Root.negative) Frame20.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root20
