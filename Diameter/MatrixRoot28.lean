module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot28Gram
public import Diameter.MatrixFrame28
public import Diameter.SecantPrices28
public import Diameter.StationaryOrder28
import Diameter.MatrixJoint28
import Diameter.BuildAfterMatrixRoot118Part1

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

theorem checked : data.scan 0 56 = true := by
  have r0 : data.scan 0 20 = true := by decide +kernel
  have r20 : data.scan 20 8 = true := by decide +kernel
  have h28 : data.scan 0 28 = true :=
    Winning.join (a := 0) (b := 20) (c := 8) r0 r20
  have r28 : data.scan 28 6 = true := by decide +kernel
  have h34 : data.scan 0 34 = true :=
    Winning.join (a := 0) (b := 28) (c := 6) h28 r28
  have r34 : data.scan 34 5 = true := by decide +kernel
  have h39 : data.scan 0 39 = true :=
    Winning.join (a := 0) (b := 34) (c := 5) h34 r34
  have r39 : data.scan 39 5 = true := by decide +kernel
  have h44 : data.scan 0 44 = true :=
    Winning.join (a := 0) (b := 39) (c := 5) h39 r39
  have r44 : data.scan 44 4 = true := by decide +kernel
  have h48 : data.scan 0 48 = true :=
    Winning.join (a := 0) (b := 44) (c := 4) h44 r44
  have r48 : data.scan 48 4 = true := by decide +kernel
  have h52 : data.scan 0 52 = true :=
    Winning.join (a := 0) (b := 48) (c := 4) h48 r48
  have r52 : data.scan 52 4 = true := by decide +kernel
  have h56 : data.scan 0 56 = true :=
    Winning.join (a := 0) (b := 52) (c := 4) h52 r52
  exact h56

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 14) root
      (fun i j => Secant.Order28.L 480 i j) (fun i j => Secant.Order28.K 480 i j)
      tau delta 0.02 0.10) :=
  Winning.negative (X := data) (@Order28Root.negative) Frame28.checked ready root_mem checked

end Erdos1045.SecantMatrix.Root28
