module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame68
public import Diameter.MatrixRoot68Gram
public import Diameter.SecantFamily68
public import Diameter.StationaryCenter68
import Diameter.MatrixRoot66
import Diameter.BuildAfterSmallCert10R28Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Root68

open Stationary.Order68
open Secant.Order68 (family priceL priceK tau delta)

def data : Balanced.Input 34 where
  F := Frame68.values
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

end Erdos1045.SecantMatrix.Root68
