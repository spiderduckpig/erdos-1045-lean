module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame72
public import Diameter.MatrixRoot72Gram
public import Diameter.SecantFamily72
public import Diameter.StationaryCenter72
import Diameter.MatrixRoot70
import Diameter.BuildAfterIntervalScoresSmall

@[expose] public section

namespace Erdos1045.SecantMatrix.Root72

open Stationary.Order72
open Secant.Order72 (family priceL priceK tau delta)

def data : Balanced.Input 36 where
  F := Frame72.values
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

end Erdos1045.SecantMatrix.Root72
