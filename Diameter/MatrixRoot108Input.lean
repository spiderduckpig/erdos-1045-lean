module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame108
public import Diameter.MatrixRoot108Gram
public import Diameter.SecantFamily108
public import Diameter.StationaryCenter108
import Diameter.MatrixRoot106
import Diameter.BuildAfterSecantClose104

@[expose] public section

namespace Erdos1045.SecantMatrix.Root108

open Stationary.Order108
open Secant.Order108 (family priceL priceK tau delta)

def data : Balanced.Input 54 where
  F := Frame108.values
  center := center
  family := family
  code := 68719214592
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root108
