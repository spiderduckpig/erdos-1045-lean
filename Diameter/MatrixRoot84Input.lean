module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame84
public import Diameter.MatrixRoot84Gram
public import Diameter.SecantFamily84
public import Diameter.StationaryCenter84
import Diameter.MatrixRoot82
import Diameter.BuildAfterSecantClose50

@[expose] public section

namespace Erdos1045.SecantMatrix.Root84

open Stationary.Order84
open Secant.Order84 (family priceL priceK tau delta)

def data : Balanced.Input 42 where
  F := Frame84.values
  center := center
  family := family
  code := 268419072
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root84
