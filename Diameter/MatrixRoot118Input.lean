module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame118
public import Diameter.MatrixRoot118Gram
public import Diameter.SecantFamily118
public import Diameter.StationaryCenter118
import Diameter.MatrixRoot116
import Diameter.BuildAfterStationarySamples120Part02

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

open Stationary.Order118
open Secant.Order118 (family priceL priceK tau delta)

def data : Balanced.Input 59 where
  F := Frame118.values
  center := center
  family := family
  code := 549754765312
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root118
