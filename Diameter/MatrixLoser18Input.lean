module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector18
public import Diameter.MatrixLoser18Data
public import Diameter.MatrixOrder18
public import Diameter.SecantTicks18
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterStationaryGrid90

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

open Enclosure
open Secant.Order18 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 18 where
  z := Z code
  l i j := Secant.Order18.digit (Ldigits code) (Secant.Order18.pair i j)
  k i j := Secant.Order18.digit (Kdigits code) (Secant.Order18.pair i j)

def pairData (code : ℕ) : PairData 18 (Fin 18) where
  z i := (Z code i).box Secant.Order18.scale
  L i j := QI.point (Secant.Order18.L code i j)
  K i j := QI.point (Secant.Order18.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 9 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 18)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 9 code) (QI.point (gap code)) +
    Layer18.table.lookup (Filters.word 9 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order18.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer18.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser18
