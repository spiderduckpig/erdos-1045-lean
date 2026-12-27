module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame74
public import Diameter.MatrixRoot74Gram
public import Diameter.SecantFamily74
public import Diameter.StationaryCenter74
import Diameter.MatrixRoot72
import Diameter.BuildAfterIntervalNodesF

@[expose] public section

namespace Erdos1045.SecantMatrix.Root74

open Stationary.Order74
open Secant.Order74 (family priceL priceK tau delta)

def data : Balanced.Input 37 where
  F := Frame74.values
  center := center
  family := family
  code := 16773120
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root74
