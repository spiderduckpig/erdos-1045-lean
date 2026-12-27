module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame124
public import Diameter.MatrixRoot124Gram
public import Diameter.SecantFamily124
public import Diameter.StationaryCenter124
import Diameter.MatrixRoot122
import Diameter.BuildAfterStationarySamples126Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

open Stationary.Order124
open Secant.Order124 (family priceL priceK tau delta)

def data : Balanced.Input 62 where
  F := Frame124.values
  center := center
  family := family
  code := 2199021158400
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root124
