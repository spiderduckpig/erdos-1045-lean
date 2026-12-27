module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame50
public import Diameter.MatrixRoot50Gram
public import Diameter.SecantFamily50
public import Diameter.StationaryCenter50
import Diameter.MatrixRoot48
import Diameter.BuildAfterSmallCert10R21Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Root50

open Stationary.Order50
open Secant.Order50 (family priceL priceK tau delta)

def data : Balanced.Input 25 where
  F := Frame50.values
  center := center
  family := family
  code := 65280
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root50
