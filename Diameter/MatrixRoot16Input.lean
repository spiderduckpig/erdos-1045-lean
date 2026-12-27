module

public import Diameter.MatrixFixedScan
public import Diameter.MatrixRegular
public import Diameter.MatrixOrder16Link
public import Diameter.SecantPrices16
public import Diameter.SecantComparison
public import Diameter.StationaryOrder16
public import Diameter.StationaryBoxes
import Diameter.SecantBoxes16
import Diameter.BuildAfterWordLowAngles

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

open Enclosure Stationary.Order16
open Secant.Order16 (tau delta)

def pairData : PairData 16 (Fin 16) where
  z := Stationary.Grid.vertexBox center
  L i j := QI.point (Secant.Order16.L 24 i j)
  K i j := QI.point (Secant.Order16.K 24 i j)
  lam := Stationary.Grid.weightBox center

noncomputable def L (i j : Fin 16) : ℝ := Secant.Order16.L 24 i j
noncomputable def K (i j : Fin 16) : ℝ := Secant.Order16.K 24 i j

def terms : ℕ := 40

def measurements : RowBoxes 8 (Coord 16) := Regular.measurements 8 terms

def sector : SectorBoxes 8 :=
  Regular.coefficients (Word.canonical 8) terms tau delta 0.02 0.10

def entries : Fixed.FTable (Coord 16) :=
  Fixed.rawStationary pairData (Word.endpoints (Word.canonical 8)) sector measurements

def checkRows (a b : ℕ) : Bool :=
  Fixed.scan (Fixed.plain entries) Order16Root.centers a b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem input : pairData.Holds (Stationary.points root) L K (Stationary.weights root) where
  z_mem := Stationary.Grid.holds_vertexBox root_mem
  L_mem i j _ := QI.holds_point _
  K_mem i j _ := QI.holds_point _
  lam_mem := Stationary.Grid.holds_weightBox root_mem
  away := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem measurements_hold : measurements.Holds
    (Secant.rows Secant.grid Secant.mid (Secant.epsilon 8)) :=
  Regular.measurements_hold 8 terms (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sector_hold : sector.Holds
    (Secant.data (Word.canonical 8) tau delta 0.02 (Secant.epsilon 8) (Secant.cosine 8) 0.10) := by
  have h := Regular.coefficients_hold (Word.canonical 8) terms tau delta 0.02 0.10
    (by decide +kernel)
  rw [show ((0.02 : ℚ) : ℝ) = 0.02 by norm_num, show ((0.10 : ℚ) : ℝ) = 0.10 by norm_num] at h
  exact h

theorem negative_of_scan (h : checkRows 0 32 = true) :
    NegDef (Secant.winningMatrix (Word.canonical 8) root L K tau delta 0.02 0.10) :=
  Fixed.stationary_negative (n := 16) Order16.verifiedRoot
    (Word.endpoints (Word.canonical 8)) input sector_hold measurements_hold h

end Erdos1045.SecantMatrix.Root16
