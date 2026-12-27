module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector20
public import Diameter.MatrixLoser20Data
public import Diameter.MatrixOrder20
public import Diameter.SecantTicks20
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterIntervalPotentialProofD

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

open Enclosure
open Secant.Order20 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 20 where
  z := Z code
  l i j := Secant.Order20.digit (Ldigits code) (Secant.Order20.pair i j)
  k i j := Secant.Order20.digit (Kdigits code) (Secant.Order20.pair i j)

def pairData (code : ℕ) : PairData 20 (Fin 20) where
  z i := (Z code i).box Secant.Order20.scale
  L i j := QI.point (Secant.Order20.L code i j)
  K i j := QI.point (Secant.Order20.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 10 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 20)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 10 code) (QI.point (gap code)) +
    Layer20.table.lookup (Filters.word 10 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order20.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer20.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser20
