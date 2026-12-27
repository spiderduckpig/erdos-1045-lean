module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame60
public import Diameter.MatrixRoot60Gram
public import Diameter.SecantFamily60
public import Diameter.StationaryCenter60
import Diameter.MatrixRoot58
import Diameter.BuildAfterStationaryGrid52

@[expose] public section

namespace Erdos1045.SecantMatrix.Root60

open Stationary.Order60
open Secant.Order60 (family priceL priceK tau delta)

def data : Balanced.Input 30 where
  F := Frame60.values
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

end Erdos1045.SecantMatrix.Root60
