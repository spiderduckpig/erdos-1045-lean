module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector28
public import Diameter.MatrixLoser28Data
public import Diameter.MatrixOrder28
public import Diameter.SecantTicks28
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterSecantFinal24

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser28

open Enclosure
open Secant.Order28 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 28 where
  z := Z code
  l i j := Secant.Order28.digit (Ldigits code) (Secant.Order28.pair i j)
  k i j := Secant.Order28.digit (Kdigits code) (Secant.Order28.pair i j)

def pairData (code : ℕ) : PairData 28 (Fin 28) where
  z i := (Z code i).box Secant.Order28.scale
  L i j := QI.point (Secant.Order28.L code i j)
  K i j := QI.point (Secant.Order28.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 14 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 28)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 14 code) (QI.point (gap code)) +
    Layer28.table.lookup (Filters.word 14 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order28.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer28.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser28
