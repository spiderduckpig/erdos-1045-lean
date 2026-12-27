module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame70
public import Diameter.MatrixRoot70Gram
public import Diameter.SecantFamily70
public import Diameter.StationaryCenter70
import Diameter.MatrixRoot68
import Diameter.BuildAfterSmallCert10R29Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Root70

open Stationary.Order70
open Secant.Order70 (family priceL priceK tau delta)

def data : Balanced.Input 35 where
  F := Frame70.values
  center := center
  family := family
  code := 8384512
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root70
