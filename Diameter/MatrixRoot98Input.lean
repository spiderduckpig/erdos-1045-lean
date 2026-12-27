module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame98
public import Diameter.MatrixRoot98Gram
public import Diameter.SecantFamily98
public import Diameter.StationaryCenter98
import Diameter.MatrixRoot96
import Diameter.BuildAfterStationaryGrid104MidPart02

@[expose] public section

namespace Erdos1045.SecantMatrix.Root98

open Stationary.Order98
open Secant.Order98 (family priceL priceK tau delta)

def data : Balanced.Input 49 where
  F := Frame98.values
  center := center
  family := family
  code := 4294901760
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root98
