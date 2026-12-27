module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame116
public import Diameter.MatrixRoot116Gram
public import Diameter.SecantFamily116
public import Diameter.StationaryCenter116
import Diameter.MatrixRoot114
import Diameter.BuildAfterStationarySamples120MidPart03

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

open Stationary.Order116
open Secant.Order116 (family priceL priceK tau delta)

def data : Balanced.Input 58 where
  F := Frame116.values
  center := center
  family := family
  code := 274877382656
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root116
