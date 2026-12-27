module

public import Diameter.MatrixLoser16Fast
public import Diameter.MatrixDirect
import Diameter.BuildAfterSecantExclusion16

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

open Secant.Order16 (tau delta losing transBox transBox_holds)

def directEntries (code : ℕ) : Fixed.FTable (Option (Coord 16)) :=
  Fixed.Direct.exclusion (pairData code) (Filters.word 8 code) (QI.point (gap code))
    (Frame16.values.sector (sector code)) (Fixed.Direct.frame Frame16.values 8)
    (Fixed.roundRow (transBox code))

def directRows (code a b : ℕ) : Bool :=
  Fixed.scan (Fixed.extended (directEntries code)) (Order16.centers code) a b

theorem negative_of_direct {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 8 code))) - t ≤ (gap code : ℝ))
    (h : directRows code 0 33 = true) :
    NegDef (Secant.losingMatrix (Filters.word 8 code) (Secant.reference (Filters.word 8 code))
      (L code) (K code) (lam code) t tau delta) :=
  Fixed.Direct.exclusion_negative (m := 8) (Order16.verified hc)
    (Filters.word 8 code) (input hc) (of_decide_eq_true (List.all_eq_true.mp safe code hc))
    (Frame16.checked.sector (sector_hold code)) (fun _ => rfl) (Fixed.Direct.frame_holds Frame16.checked)
    (Fixed.Sparse.supported _ _ _) (Fixed.valid_round (transBox_holds code)) ht h

end Erdos1045.SecantMatrix.Loser16
