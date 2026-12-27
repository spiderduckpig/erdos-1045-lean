module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot26Gram
public import Diameter.MatrixFrame26
public import Diameter.SecantPrices26
public import Diameter.StationaryOrder26
public import Diameter.ProjectionBalancedPacked
public import Diameter.SecantFamily26

@[expose] public section

namespace Erdos1045.SecantMatrix.Root26

open Stationary.Order26
open Secant.Order26 (tau delta)

def data : Winning 13 where
  frame := Frame26.values
  center := center
  tau := tau
  delta := delta
  L := Secant.Order26.L 240
  K := Secant.Order26.K 240
  grid := Order26Root.centers

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem ready : data.Ready := by decide +kernel

def packedInput : Balanced.Input 13 where
  F := data.frame
  center := data.center
  family := Secant.Order26.family
  code := 240
  tau := data.tau
  delta := data.delta

def packedBlock (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain packedInput.packedEntries) data.grid start count

set_option Elab.async false

private theorem packedReady : packedInput.Ready := by decide +kernel

private theorem packedMild : packedInput.Mild := by decide +kernel

private theorem r0 : packedBlock 0 20 = true := by decide +kernel

private theorem r20 : packedBlock 20 10 = true := by decide +kernel

private theorem r30 : packedBlock 30 8 = true := by decide +kernel

private theorem r38 : packedBlock 38 8 = true := by decide +kernel

private theorem r46 : packedBlock 46 6 = true := by decide +kernel

private theorem packedChecked : packedBlock 0 52 = true := by
  have h30 : packedBlock 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 10) r0 r20
  have h38 : packedBlock 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 8) h30 r30
  have h46 : packedBlock 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 8) h38 r38
  have h52 : packedBlock 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 6) h46 r46
  exact h52

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 13) root
      (fun i j => Secant.Order26.L 240 i j) (fun i j => Secant.Order26.K 240 i j)
      tau delta 0.02 0.10) :=
  Balanced.packed_negative (X := packedInput) (C := data.grid)
    (@Order26Root.negative) Frame26.checked packedReady packedMild packedChecked root_mem

end Erdos1045.SecantMatrix.Root26
