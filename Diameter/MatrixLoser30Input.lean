module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector30
public import Diameter.MatrixLoser30Data
public import Diameter.MatrixOrder30
public import Diameter.SecantTicks30
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterStationaryGrid126

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser30

open Enclosure
open Secant.Order30 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 30 where
  z := Z code
  l i j := Secant.Order30.digit (Ldigits code) (Secant.Order30.pair i j)
  k i j := Secant.Order30.digit (Kdigits code) (Secant.Order30.pair i j)

def pairData (code : ℕ) : PairData 30 (Fin 30) where
  z i := (Z code i).box Secant.Order30.scale
  L i j := QI.point (Secant.Order30.L code i j)
  K i j := QI.point (Secant.Order30.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 15 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 30)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 15 code) (QI.point (gap code)) +
    Layer30.table.lookup (Filters.word 15 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order30.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer30.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser30
