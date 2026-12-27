module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector14
public import Diameter.MatrixLoser14Data
public import Diameter.MatrixOrder14
public import Diameter.SecantTicks14
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterStationarySamples80Part04

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser14

open Enclosure
open Secant.Order14 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 14 where
  z := Z code
  l i j := Secant.Order14.digit (Ldigits code) (Secant.Order14.pair i j)
  k i j := Secant.Order14.digit (Kdigits code) (Secant.Order14.pair i j)

def pairData (code : ℕ) : PairData 14 (Fin 14) where
  z i := (Z code i).box Secant.Order14.scale
  L i j := QI.point (Secant.Order14.L code i j)
  K i j := QI.point (Secant.Order14.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 7 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 14)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 7 code) (QI.point (gap code)) +
    Layer14.table.lookup (Filters.word 7 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order14.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer14.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser14
