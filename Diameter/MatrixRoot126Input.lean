module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame126
public import Diameter.MatrixRoot126Gram
public import Diameter.SecantFamily126
public import Diameter.StationaryCenter126
import Diameter.MatrixRoot124

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

open Stationary.Order126
open Secant.Order126 (family priceL priceK tau delta)

def data : Balanced.Input 63 where
  F := Frame126.values
  center := center
  family := family
  code := 4398044413952
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root126
