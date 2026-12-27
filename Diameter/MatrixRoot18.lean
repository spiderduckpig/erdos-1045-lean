module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot18Gram
public import Diameter.MatrixFrame18
public import Diameter.SecantPrices18
public import Diameter.StationaryOrder18
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily18
import Diameter.BuildGroup0379

@[expose] public section

namespace Erdos1045.SecantMatrix.Root18

open Stationary.Order18
open Secant.Order18 (tau delta)

def data : Winning 9 where
  frame := Frame18.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order18.L 56
  K := Secant.Order18.K 56
  grid := Order18Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 9 where
  F := data.frame
  center := data.center
  family := Secant.Order18.family
  code := 56
  tau := data.tau
  delta := data.delta

def packedBlock (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain packedInput.packedEntries) data.grid start count

set_option Elab.async false

private theorem packedReady : packedInput.Ready := by decide +kernel

private theorem packedMild : packedInput.Mild := by decide +kernel

private theorem r0 : packedBlock 0 24 = true := by decide +kernel

private theorem r24 : packedBlock 24 12 = true := by decide +kernel

private theorem packedChecked : packedBlock 0 36 = true := by
  have h36 : packedBlock 0 36 = true :=
    Fixed.scan_join (a := 0) (b := 24) (c := 12) r0 r24
  exact h36

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 9) root
      (fun i j => Secant.Order18.L 56 i j) (fun i j => Secant.Order18.K 56 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order18Root.negative) Frame18.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root18
