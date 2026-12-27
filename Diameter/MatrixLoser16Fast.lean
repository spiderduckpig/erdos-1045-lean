module

public import Diameter.MatrixLoser16Input
public import Diameter.MatrixFrame16
public import Diameter.MatrixFast

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

open Secant.Order16 (tau delta losing transBox transBox_holds)

def fastEntries (code : ℕ) : Fixed.FTable (Option (Coord 16)) :=
  Fixed.Fast.exclusion (pairData code) (Filters.word 8 code) (QI.point (gap code))
    (Frame16.values.sector (sector code)) (Frame16.values.rows 8) (transBox code)

def fastRows (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (fastEntries code)) (Order16.centers code) a b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem safe : losing.all (fun code => decide (Fixed.Fast.Safe (pairData code))) = true :=
  by decide +kernel

theorem negative_of_fast {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 8 code))) - t ≤ (gap code : ℝ))
    (h : fastRows code 0 33 = true) :
    NegDef (Secant.losingMatrix (Filters.word 8 code) (Secant.reference (Filters.word 8 code))
      (L code) (K code) (lam code) t tau delta) :=
  Fixed.Fast.exclusion_negative (m := 8) (Order16.verified hc)
    (Filters.word 8 code) (input hc) (of_decide_eq_true (List.all_eq_true.mp safe code hc))
    (Frame16.checked.sector (sector_hold code)) Frame16.checked.rows
    (Fixed.Sparse.supported _ _ _) (transBox_holds code) ht h

end Erdos1045.SecantMatrix.Loser16
