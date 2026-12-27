module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector22
public import Diameter.MatrixLoser22Data
public import Diameter.MatrixOrder22
public import Diameter.SecantTicks22
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterStationarySamples108MidPart01

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

open Enclosure
open Secant.Order22 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 22 where
  z := Z code
  l i j := Secant.Order22.digit (Ldigits code) (Secant.Order22.pair i j)
  k i j := Secant.Order22.digit (Kdigits code) (Secant.Order22.pair i j)

def pairData (code : ℕ) : PairData 22 (Fin 22) where
  z i := (Z code i).box Secant.Order22.scale
  L i j := QI.point (Secant.Order22.L code i j)
  K i j := QI.point (Secant.Order22.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 11 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 22)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 11 code) (QI.point (gap code)) +
    Layer22.table.lookup (Filters.word 11 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order22.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer22.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser22
