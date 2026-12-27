module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame122
public import Diameter.MatrixRoot122Gram
public import Diameter.SecantFamily122
public import Diameter.StationaryCenter122
import Diameter.MatrixRoot120
import Diameter.BuildAfterMatrixJoint30

@[expose] public section

namespace Erdos1045.SecantMatrix.Root122

open Stationary.Order122
open Secant.Order122 (family priceL priceK tau delta)

def data : Balanced.Input 61 where
  F := Frame122.values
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

end Erdos1045.SecantMatrix.Root122
