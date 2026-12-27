module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame96
public import Diameter.MatrixRoot96Gram
public import Diameter.SecantFamily96
public import Diameter.StationaryCenter96
import Diameter.MatrixRoot94

@[expose] public section

namespace Erdos1045.SecantMatrix.Root96

open Stationary.Order96
open Secant.Order96 (family priceL priceK tau delta)

def data : Balanced.Input 48 where
  F := Frame96.values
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

end Erdos1045.SecantMatrix.Root96
