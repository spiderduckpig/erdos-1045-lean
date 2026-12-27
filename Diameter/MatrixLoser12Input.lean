module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector12
public import Diameter.MatrixLoser12Data
public import Diameter.MatrixOrder12
public import Diameter.SecantTicks12
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterStationaryAngles56

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser12

open Enclosure
open Secant.Order12 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 12 where
  z := Z code
  l i j := Secant.Order12.digit (Ldigits code) (Secant.Order12.pair i j)
  k i j := Secant.Order12.digit (Kdigits code) (Secant.Order12.pair i j)

def pairData (code : ℕ) : PairData 12 (Fin 12) where
  z i := (Z code i).box Secant.Order12.scale
  L i j := QI.point (Secant.Order12.L code i j)
  K i j := QI.point (Secant.Order12.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 6 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 12)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 6 code) (QI.point (gap code)) +
    Layer12.table.lookup (Filters.word 6 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order12.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer12.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser12
