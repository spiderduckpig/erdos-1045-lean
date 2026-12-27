module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot20Gram
public import Diameter.MatrixFrame20
public import Diameter.SecantPrices20
public import Diameter.StationaryOrder20
import Diameter.SecantBoxes20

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

theorem checked : data.scan 0 40 = true := by
  have r0 : data.scan 0 20 = true := by decide +kernel
  have r20 : data.scan 20 8 = true := by decide +kernel
  have h28 : data.scan 0 28 = true :=
    Winning.join (a := 0) (b := 20) (c := 8) r0 r20
  have r28 : data.scan 28 6 = true := by decide +kernel
  have h34 : data.scan 0 34 = true :=
    Winning.join (a := 0) (b := 28) (c := 6) h28 r28
  have r34 : data.scan 34 6 = true := by decide +kernel
  have h40 : data.scan 0 40 = true :=
    Winning.join (a := 0) (b := 34) (c := 6) h34 r34
  exact h40

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 10) root
      (fun i j => Secant.Order20.L 56 i j) (fun i j => Secant.Order20.K 56 i j)
      tau delta 0.02 0.10) :=
  Winning.negative (X := data) (@Order20Root.negative) Frame20.checked ready root_mem checked

end Erdos1045.SecantMatrix.Root20
