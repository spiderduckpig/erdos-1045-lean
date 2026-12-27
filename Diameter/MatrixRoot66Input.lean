module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame66
public import Diameter.MatrixRoot66Gram
public import Diameter.SecantFamily66
public import Diameter.StationaryCenter66
import Diameter.MatrixRoot64
import Diameter.BuildAfterSmallCert10R27Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Root66

open Stationary.Order66
open Secant.Order66 (family priceL priceK tau delta)

def data : Balanced.Input 33 where
  F := Frame66.values
  center := center
  family := family
  code := 4192256
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root66
