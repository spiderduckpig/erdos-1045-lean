module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame92
public import Diameter.MatrixRoot92Gram
public import Diameter.SecantFamily92
public import Diameter.StationaryCenter92
import Diameter.MatrixRoot90

@[expose] public section

namespace Erdos1045.SecantMatrix.Root92

open Stationary.Order92
open Secant.Order92 (family priceL priceK tau delta)

def data : Balanced.Input 46 where
  F := Frame92.values
  center := center
  family := family
  code := 1073709056
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root92
