module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector26
public import Diameter.MatrixLoser26Data
public import Diameter.MatrixOrder26
public import Diameter.SecantTicks26
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterStationarySamples120MidPart01

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser26

open Enclosure
open Secant.Order26 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 26 where
  z := Z code
  l i j := Secant.Order26.digit (Ldigits code) (Secant.Order26.pair i j)
  k i j := Secant.Order26.digit (Kdigits code) (Secant.Order26.pair i j)

def pairData (code : ℕ) : PairData 26 (Fin 26) where
  z i := (Z code i).box Secant.Order26.scale
  L i j := QI.point (Secant.Order26.L code i j)
  K i j := QI.point (Secant.Order26.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 13 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 26)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 13 code) (QI.point (gap code)) +
    Layer26.table.lookup (Filters.word 13 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order26.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer26.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser26
