module

public import Diameter.MatrixDigits
public import Diameter.MatrixSector32
public import Diameter.MatrixLoser32Data
public import Diameter.MatrixOrder32
public import Diameter.SecantTicks32
public import Diameter.SecantFamilyReference

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser32

open Enclosure
open Secant.Order32 (Z Ldigits Kdigits)

def inputs (code : ℕ) : Fixed.Digits.Input 32 where
  z := Z code
  l i j := Secant.Order32.digit (Ldigits code) (Secant.Order32.pair i j)
  k i j := Secant.Order32.digit (Kdigits code) (Secant.Order32.pair i j)

def pairData (code : ℕ) : PairData 32 (Fin 32) where
  z i := (Z code i).box Secant.Order32.scale
  L i j := QI.point (Secant.Order32.L code i j)
  K i j := QI.point (Secant.Order32.K code i j)
  lam i := QI.point (lamQ code i)

def transverse (code : ℕ) : Fin 16 → Fixed.Ball :=
  Fixed.roundRow (Secant.Price.Family.transverseBox 40 code)

noncomputable def entries (code : ℕ) : Fixed.FTable (Option (Coord 32)) :=
  Fixed.Digits.poly (inputs code) (pairData code) (Filters.word 16 code) (QI.point (gap code)) +
    Layer32.table.lookup (Filters.word 16 code) (transverse code)

noncomputable def test (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order32.centers code) a b

def good (code : ℕ) : Bool :=
  decide ((inputs code).Safe ∧ (pairData code).Separated)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem ready : Layer32.table.Ready := by decide +kernel

end Erdos1045.SecantMatrix.Loser32
