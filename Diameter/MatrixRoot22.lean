module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot22Gram
public import Diameter.MatrixFrame22
public import Diameter.SecantPrices22
public import Diameter.StationaryOrder22
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily22
import Diameter.BuildGroup0364

@[expose] public section

namespace Erdos1045.SecantMatrix.Root22

open Stationary.Order22
open Secant.Order22 (tau delta)

def data : Winning 11 where
  frame := Frame22.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order22.L 112
  K := Secant.Order22.K 112
  grid := Order22Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 11 where
  F := data.frame
  center := data.center
  family := Secant.Order22.family
  code := 112
  tau := data.tau
  delta := data.delta

def packedBlock (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain packedInput.packedEntries) data.grid start count

set_option Elab.async false

private theorem packedReady : packedInput.Ready := by decide +kernel

private theorem packedMild : packedInput.Mild := by decide +kernel

private theorem r0 : packedBlock 0 22 = true := by decide +kernel

private theorem r22 : packedBlock 22 12 = true := by decide +kernel

private theorem r34 : packedBlock 34 10 = true := by decide +kernel

private theorem packedChecked : packedBlock 0 44 = true := by
  have h34 : packedBlock 0 34 = true :=
    Fixed.scan_join (a := 0) (b := 22) (c := 12) r0 r22
  have h44 : packedBlock 0 44 = true :=
    Fixed.scan_join (a := 0) (b := 34) (c := 10) h34 r34
  exact h44

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 11) root
      (fun i j => Secant.Order22.L 112 i j) (fun i j => Secant.Order22.K 112 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order22Root.negative) Frame22.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root22
