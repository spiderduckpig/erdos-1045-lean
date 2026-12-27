module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame62
public import Diameter.MatrixRoot62Gram
public import Diameter.SecantFamily62
public import Diameter.StationaryCenter62
import Diameter.MatrixRoot60
import Diameter.BuildAfterStationaryGrid54

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

open Stationary.Order62
open Secant.Order62 (family priceL priceK tau delta)

def data : Balanced.Input 31 where
  F := Frame62.values
  center := center
  family := family
  code := 1047552
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root62
