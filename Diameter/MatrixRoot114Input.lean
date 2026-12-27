module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame114
public import Diameter.MatrixRoot114Gram
public import Diameter.SecantFamily114
public import Diameter.StationaryCenter114
import Diameter.MatrixRoot112
import Diameter.BuildAfterIntervalProofG

@[expose] public section

namespace Erdos1045.SecantMatrix.Root114

open Stationary.Order114
open Secant.Order114 (family priceL priceK tau delta)

def data : Balanced.Input 57 where
  F := Frame114.values
  center := center
  family := family
  code := 274877382656
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root114
