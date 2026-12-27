module

public import Diameter.MatrixFixedBorder
public import Diameter.MatrixLoser16Data
public import Diameter.MatrixRoot16Input
public import Diameter.SecantBoxes16

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

open Enclosure
open Secant.Order16 (tau delta losing box box_holds transBox transBox_holds)

def pairData (code : ℕ) : PairData 16 (Fin 16) where
  z := box code
  L i j := QI.point (Secant.Order16.L code i j)
  K i j := QI.point (Secant.Order16.K code i j)
  lam i := QI.point (lamQ code i)

noncomputable def L (code : ℕ) (i j : Fin 16) : ℝ := Secant.Order16.L code i j
noncomputable def K (code : ℕ) (i j : Fin 16) : ℝ := Secant.Order16.K code i j

def sector (code : ℕ) : SectorBoxes 8 :=
  Regular.coefficients (Filters.word 8 code) Root16.terms tau delta 0 0

def entries (code : ℕ) : Fixed.FTable (Option (Coord 16)) :=
  Fixed.rawExclusion (pairData code) (Word.endpoints (Filters.word 8 code))
    (QI.point (gap code)) (sector code) Root16.measurements (transBox code)

def checkRows (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (entries code)) (Order16.centers code) a b

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 12000 in
theorem separated : losing.all (fun code => decide (pairData code).Separated) = true :=
  by decide +kernel

theorem input {code : ℕ} (hc : code ∈ losing) :
    (pairData code).Holds (Secant.reference (Filters.word 8 code)) (L code) (K code) (lam code) where
  z_mem := box_holds hc
  L_mem _ _ _ := QI.holds_point _
  K_mem _ _ _ := QI.holds_point _
  lam_mem _ := QI.holds_point _
  away := of_decide_eq_true (List.all_eq_true.mp separated code hc)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sector_hold (code : ℕ) : (sector code).Holds
    (Secant.data (Filters.word 8 code) tau delta 0 (Secant.epsilon 8) (Secant.cosine 8) 0) := by
  have h := Regular.coefficients_hold (Filters.word 8 code) Root16.terms tau delta 0 0
    (by decide +kernel)
  rw [Rat.cast_zero] at h
  exact h

theorem negative_of_scan {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 8 code))) - t ≤ (gap code : ℝ))
    (h : checkRows code 0 33 = true) :
    NegDef (Secant.losingMatrix (Filters.word 8 code) (Secant.reference (Filters.word 8 code))
      (L code) (K code) (lam code) t tau delta) :=
  Fixed.exclusion_negative (n := 16) (Order16.verified hc)
    (Word.endpoints (Filters.word 8 code)) (input hc) (sector_hold code)
    Root16.measurements_hold (transBox_holds code) ht h

end Erdos1045.SecantMatrix.Loser16
