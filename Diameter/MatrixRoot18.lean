module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot18Gram
public import Diameter.MatrixFrame18
public import Diameter.SecantPrices18
public import Diameter.StationaryOrder18
import Diameter.SecantBoxes18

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

theorem checked : data.scan 0 36 = true := by
  have r0 : data.scan 0 20 = true := by decide +kernel
  have r20 : data.scan 20 8 = true := by decide +kernel
  have h28 : data.scan 0 28 = true :=
    Winning.join (a := 0) (b := 20) (c := 8) r0 r20
  have r28 : data.scan 28 6 = true := by decide +kernel
  have h34 : data.scan 0 34 = true :=
    Winning.join (a := 0) (b := 28) (c := 6) h28 r28
  have r34 : data.scan 34 2 = true := by decide +kernel
  have h36 : data.scan 0 36 = true :=
    Winning.join (a := 0) (b := 34) (c := 2) h34 r34
  exact h36

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 9) root
      (fun i j => Secant.Order18.L 56 i j) (fun i j => Secant.Order18.K 56 i j)
      tau delta 0.02 0.10) :=
  Winning.negative (X := data) (@Order18Root.negative) Frame18.checked ready root_mem checked

end Erdos1045.SecantMatrix.Root18
