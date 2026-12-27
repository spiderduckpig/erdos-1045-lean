module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame112
public import Diameter.MatrixRoot112Gram
public import Diameter.SecantFamily112
public import Diameter.StationaryCenter112
import Diameter.MatrixRoot110
import Diameter.BuildAfterStationarySamples116Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Root112

open Stationary.Order112
open Secant.Order112 (family priceL priceK tau delta)

def data : Balanced.Input 56 where
  F := Frame112.values
  center := center
  family := family
  code := 137438429184
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root112
