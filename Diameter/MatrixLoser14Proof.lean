module

public import Diameter.MatrixLoser14Input
public import Diameter.SecantBoxes14
public import Diameter.MatrixDigitsCheck
import Diameter.BuildAfterSecantExclusion14

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser14

open Secant.Order14 (tau delta losing priceL priceK)

theorem ready_inputs {code : ℕ} (hg : good code = true) :
    (inputs code).Safe ∧ (pairData code).Separated :=
  of_decide_eq_true hg

theorem pair_holds {code : ℕ} (hc : code ∈ losing) (hg : good code = true) :
    (pairData code).Holds (Secant.reference (Filters.word 7 code))
      (priceL code) (priceK code) (lam code) :=
  ⟨Secant.Order14.box_holds hc, fun _ _ _ => QI.holds_point _,
    fun _ _ _ => QI.holds_point _, fun _ => QI.holds_point _, (ready_inputs hg).2⟩

theorem covers {code : ℕ} (hc : code ∈ losing) (hg : good code = true) :
    (inputs code).Covers (Secant.reference (Filters.word 7 code))
      (priceL code) (priceK code) := by
  apply Fixed.Digits.covers (ready_inputs hg).1
  · intro i
    simpa only [Secant.Order14.scale, Nat.cast_ofNat, inputs] using Secant.Order14.reference_near hc i
  · intro i j
    simp only [priceL, Secant.Order14.L, inputs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Int.cast_natCast]
  · intro i j
    simp only [priceK, Secant.Order14.K, inputs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Int.cast_natCast]

theorem negative_of_test {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 7 code))) - t ≤ (gap code : ℝ))
    (hg : good code = true) (h : test code 0 29 = true) :
    NegDef (Secant.losingMatrix (Filters.word 7 code) (Secant.reference (Filters.word 7 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  Fixed.Digits.negative (m := 7) (X := Layer14.table) (C := Order14.centers code)
    (A := inputs code) (B := pairData code) (b := transverse code) (g := gap code)
    (Filters.word 7 code) (Order14.verified hc) Frame14.checked ready Layer14.good
    (Fixed.valid_round (Secant.Order14.transBox_holds code))
    (pair_holds hc hg) (covers hc hg) ht h

end Erdos1045.SecantMatrix.Loser14
