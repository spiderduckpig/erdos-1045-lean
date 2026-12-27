module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame120
public import Diameter.MatrixRoot120Gram
public import Diameter.SecantFamily120
public import Diameter.StationaryCenter120
import Diameter.MatrixRoot118
import Diameter.BuildAfterStationarySamples122

@[expose] public section

namespace Erdos1045.SecantMatrix.Root120

open Stationary.Order120
open Secant.Order120 (family priceL priceK tau delta)

def data : Balanced.Input 60 where
  F := Frame120.values
  center := center
  family := family
  code := 1099510579200
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root120
