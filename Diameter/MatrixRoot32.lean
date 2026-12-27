module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot32Gram
public import Diameter.MatrixFrame32
public import Diameter.SecantPrices32
public import Diameter.StationaryOrder32
import Diameter.MatrixJoint32
import Diameter.BuildAfterMatrixRoot126Part0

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

theorem checked : data.scan 0 64 = true := by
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
  have r52 : data.scan 52 3 = true := by decide +kernel
  have h55 : data.scan 0 55 = true :=
    Winning.join (a := 0) (b := 52) (c := 3) h52 r52
  have r55 : data.scan 55 3 = true := by decide +kernel
  have h58 : data.scan 0 58 = true :=
    Winning.join (a := 0) (b := 55) (c := 3) h55 r55
  have r58 : data.scan 58 3 = true := by decide +kernel
  have h61 : data.scan 0 61 = true :=
    Winning.join (a := 0) (b := 58) (c := 3) h58 r58
  have r61 : data.scan 61 3 = true := by decide +kernel
  have h64 : data.scan 0 64 = true :=
    Winning.join (a := 0) (b := 61) (c := 3) h61 r61
  exact h64

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 16) root
      (fun i j => Secant.Order32.L 992 i j) (fun i j => Secant.Order32.K 992 i j)
      tau delta 0.02 0.10) :=
  Winning.negative (X := data) (@Order32Root.negative) Frame32.checked ready root_mem checked

end Erdos1045.SecantMatrix.Root32
