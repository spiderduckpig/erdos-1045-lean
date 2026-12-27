module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame58
public import Diameter.MatrixRoot58Gram
public import Diameter.SecantFamily58
public import Diameter.StationaryCenter58
import Diameter.MatrixRoot56
import Diameter.BuildAfterSecantFamily92Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Root58

open Stationary.Order58
open Secant.Order58 (family priceL priceK tau delta)

def data : Balanced.Input 29 where
  F := Frame58.values
  center := center
  family := family
  code := 523264
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root58
