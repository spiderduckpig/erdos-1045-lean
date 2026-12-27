module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame100
public import Diameter.MatrixRoot100Gram
public import Diameter.SecantFamily100
public import Diameter.StationaryCenter100
import Diameter.MatrixRoot98
import Diameter.BuildAfterSecantClose96

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

open Stationary.Order100
open Secant.Order100 (family priceL priceK tau delta)

def data : Balanced.Input 50 where
  F := Frame100.values
  center := center
  family := family
  code := 8589803520
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root100
