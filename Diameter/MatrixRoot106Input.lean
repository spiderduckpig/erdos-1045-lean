module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame106
public import Diameter.MatrixRoot106Gram
public import Diameter.SecantFamily106
public import Diameter.StationaryCenter106
import Diameter.MatrixRoot104
import Diameter.BuildAfterStationaryOrder110

@[expose] public section

namespace Erdos1045.SecantMatrix.Root106

open Stationary.Order106
open Secant.Order106 (family priceL priceK tau delta)

def data : Balanced.Input 53 where
  F := Frame106.values
  center := center
  family := family
  code := 34359476224
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root106
