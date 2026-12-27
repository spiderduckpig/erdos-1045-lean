module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame88
public import Diameter.MatrixRoot88Gram
public import Diameter.SecantFamily88
public import Diameter.StationaryCenter88
import Diameter.MatrixRoot86

@[expose] public section

namespace Erdos1045.SecantMatrix.Root88

open Stationary.Order88
open Secant.Order88 (family priceL priceK tau delta)

def data : Balanced.Input 44 where
  F := Frame88.values
  center := center
  family := family
  code := 536838144
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root88
