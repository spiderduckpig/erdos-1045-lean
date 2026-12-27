module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame110
public import Diameter.MatrixRoot110Gram
public import Diameter.SecantFamily110
public import Diameter.StationaryCenter110
import Diameter.MatrixRoot108
import Diameter.BuildAfterStationarySamples114MidPart03

@[expose] public section

namespace Erdos1045.SecantMatrix.Root110

open Stationary.Order110
open Secant.Order110 (family priceL priceK tau delta)

def data : Balanced.Input 55 where
  F := Frame110.values
  center := center
  family := family
  code := 68719214592
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root110
