module

public import Diameter.MatrixBalancedFast
public import Diameter.MatrixFrame14
public import Diameter.MatrixRoot14Gram
public import Diameter.SecantFamily14
public import Diameter.StationaryOrder14
import Diameter.SecantBoxes14
import Diameter.BuildAfterStationarySamples80Part02

@[expose] public section

namespace Erdos1045.SecantMatrix.Root14

open Stationary.Order14
open Secant.Order14 (family priceL priceK tau delta)

def data : Balanced.Input 7 where
  F := Frame14.values
  center := center
  family := family
  code := 28
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.fastEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

private theorem r0 : block 0 28 = true := by decide +kernel

theorem checked : block 0 28 = true := by
  exact r0

theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 7) root
      (priceL 28) (priceK 28) tau delta 0.02 0.10) :=
  Balanced.scan_negative (X := data) verified Frame14.checked ready checked root_mem

end Erdos1045.SecantMatrix.Root14
