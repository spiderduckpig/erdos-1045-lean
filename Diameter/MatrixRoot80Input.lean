module

public import Diameter.ProjectionBalancedPacked
public import Diameter.MatrixFrame80
public import Diameter.MatrixRoot80Gram
public import Diameter.SecantFamily80
public import Diameter.StationaryCenter80
import Diameter.MatrixRoot78
import Diameter.BuildAfterMatrixLoser12Group0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root80

open Stationary.Order80
open Secant.Order80 (family priceL priceK tau delta)

def data : Balanced.Input 40 where
  F := Frame80.values
  center := center
  family := family
  code := 67100672
  tau := tau
  delta := delta

def block (start count : ℕ) : Bool :=
  Fixed.scan (Fixed.plain data.packedEntries) centers start count

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem ready : data.Ready := by decide +kernel

theorem mild : data.Mild := by decide +kernel

end Erdos1045.SecantMatrix.Root80
