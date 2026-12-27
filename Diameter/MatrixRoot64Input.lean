module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame64
public import Diameter.MatrixRoot64Gram
public import Diameter.SecantFamily64
public import Diameter.StationaryCenter64
import Diameter.MatrixRoot62
import Diameter.BuildAfterIntervalRotations

@[expose] public section

namespace Erdos1045.SecantMatrix.Root64

open Stationary.Order64
open Secant.Order64 (family priceL priceK tau delta)

def data : Balanced.Input 32 where
  F := Frame64.values
  center := center
  family := family
  code := 2095104
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root64
