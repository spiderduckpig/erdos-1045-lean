module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector24
public import Diameter.MatrixLoser24Data
public import Diameter.MatrixOrder24
public import Diameter.SecantTicks24
public import Diameter.SecantFamilyReference
import Diameter.BuildAfterSecantClose108

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

open Enclosure
open Secant.Order24 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 24 where
  z := Z code
  l i j := Secant.Order24.digit (Ldigits code) (Secant.Order24.pair i j)
  k i j := Secant.Order24.digit (Kdigits code) (Secant.Order24.pair i j)

def pairData (code : ℕ) : PairData 24 (Fin 24) where
  z i := (Z code i).box Secant.Order24.scale
  L i j := QI.point (Secant.Order24.L code i j)
  K i j := QI.point (Secant.Order24.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 12 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 24)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 12 code) (QI.point (gap code)) +
    Layer24.table.lookup (Filters.word 12 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order24.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer24.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser24
