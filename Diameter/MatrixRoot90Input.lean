module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame90
public import Diameter.MatrixRoot90Gram
public import Diameter.SecantFamily90
public import Diameter.StationaryCenter90
import Diameter.MatrixRoot88
import Diameter.BuildAfterStationaryAngles92

@[expose] public section

namespace Erdos1045.SecantMatrix.Root90

open Stationary.Order90
open Secant.Order90 (family priceL priceK tau delta)

def data : Balanced.Input 45 where
  F := Frame90.values
  center := center
  family := family
  code := 1073709056
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root90
