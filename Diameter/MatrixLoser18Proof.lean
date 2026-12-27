module

public import Diameter.MatrixLoser18Input
public import Diameter.SecantBoxes18
public import Diameter.MatrixDigitsCheck
import Diameter.BuildGroup0385

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

open Secant.Order18 (tau delta losing priceL priceK)

theorem ready_inputs {code : ℕ} (hg : good code = true) :
    (inputs code).Safe ∧ (pairData code).Separated :=
  of_decide_eq_true hg

theorem pair_holds {code : ℕ} (hc : code ∈ losing) (hg : good code = true) :
    (pairData code).Holds (Secant.reference (Filters.word 9 code))
      (priceL code) (priceK code) (lam code) :=
  ⟨Secant.Order18.box_holds hc, fun _ _ _ => QI.holds_point _,
    fun _ _ _ => QI.holds_point _, fun _ => QI.holds_point _, (ready_inputs hg).2⟩

theorem covers {code : ℕ} (hc : code ∈ losing) (hg : good code = true) :
    (inputs code).Covers (Secant.reference (Filters.word 9 code))
      (priceL code) (priceK code) := by
  apply Fixed.Digits.covers (ready_inputs hg).1
  · intro i
    simpa only [Secant.Order18.scale, Nat.cast_ofNat, inputs] using Secant.Order18.reference_near hc i
  · intro i j
    simp only [priceL, Secant.Order18.L, inputs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Int.cast_natCast]
  · intro i j
    simp only [priceK, Secant.Order18.K, inputs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Int.cast_natCast]

theorem negative_of_test {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 9 code))) - t ≤ (gap code : ℝ))
    (hg : good code = true) (h : test code 0 37 = true) :
    NegDef (Secant.losingMatrix (Filters.word 9 code) (Secant.reference (Filters.word 9 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  Fixed.Digits.negative (m := 9) (X := Layer18.table) (C := Order18.centers code)
    (A := inputs code) (B := pairData code) (b := transverse code) (g := gap code)
    (Filters.word 9 code) (Order18.verified hc) Frame18.checked ready Layer18.good
    (Fixed.valid_round (Secant.Order18.transBox_holds code))
    (pair_holds hc hg) (covers hc hg) ht h

end Erdos1045.SecantMatrix.Loser18
