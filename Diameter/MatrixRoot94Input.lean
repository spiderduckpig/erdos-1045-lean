module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame94
public import Diameter.MatrixRoot94Gram
public import Diameter.SecantFamily94
public import Diameter.StationaryCenter94
import Diameter.MatrixRoot92
import Diameter.BuildAfterStationaryOrder96

@[expose] public section

namespace Erdos1045.SecantMatrix.Root94

open Stationary.Order94
open Secant.Order94 (family priceL priceK tau delta)

def data : Balanced.Input 47 where
  F := Frame94.values
  center := center
  family := family
  code := 2147418112
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root94
