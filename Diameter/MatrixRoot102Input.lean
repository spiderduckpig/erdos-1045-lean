module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame102
public import Diameter.MatrixRoot102Gram
public import Diameter.SecantFamily102
public import Diameter.StationaryCenter102
import Diameter.MatrixRoot100

@[expose] public section

namespace Erdos1045.SecantMatrix.Root102

open Stationary.Order102
open Secant.Order102 (family priceL priceK tau delta)

def data : Balanced.Input 51 where
  F := Frame102.values
  center := center
  family := family
  code := 17179738112
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root102
