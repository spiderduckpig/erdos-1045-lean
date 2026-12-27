module

public import Diameter.MatrixWinning
public import Diameter.MatrixRoot22Gram
public import Diameter.MatrixFrame22
public import Diameter.SecantPrices22
public import Diameter.StationaryOrder22
import Diameter.MatrixJoint22
import Diameter.BuildAfterIntervalProofJ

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

theorem checked : data.scan 0 44 = true := by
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
  exact h44

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 11) root
      (fun i j => Secant.Order22.L 112 i j) (fun i j => Secant.Order22.K 112 i j)
      tau delta 0.02 0.10) :=
  Winning.negative (X := data) (@Order22Root.negative) Frame22.checked ready root_mem checked

end Erdos1045.SecantMatrix.Root22
