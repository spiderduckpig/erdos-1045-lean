module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame82
public import Diameter.MatrixRoot82Gram
public import Diameter.SecantFamily82
public import Diameter.StationaryCenter82
import Diameter.MatrixRoot80
import Diameter.BuildAfterSecantBoxes16

@[expose] public section

namespace Erdos1045.SecantMatrix.Root82

open Stationary.Order82
open Secant.Order82 (family priceL priceK tau delta)

def data : Balanced.Input 41 where
  F := Frame82.values
  center := center
  family := family
  code := 134201344
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root82
