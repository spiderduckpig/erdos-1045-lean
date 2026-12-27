module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame104
public import Diameter.MatrixRoot104Gram
public import Diameter.SecantFamily104
public import Diameter.StationaryCenter104
import Diameter.MatrixRoot102

@[expose] public section

namespace Erdos1045.SecantMatrix.Root104

open Stationary.Order104
open Secant.Order104 (family priceL priceK tau delta)

def data : Balanced.Input 52 where
  F := Frame104.values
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

end Erdos1045.SecantMatrix.Root104
