module

public import Diameter.MatrixLoser20Input
public import Diameter.SecantBoxes20
public import Diameter.MatrixDigitsCheck
import Diameter.BuildGroup0384

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

open Secant.Order20 (tau delta losing priceL priceK)

theorem ready_inputs {code : ℕ} (hg : good code = true) :
    (inputs code).Safe ∧ (pairData code).Separated :=
  of_decide_eq_true hg

theorem pair_holds {code : ℕ} (hc : code ∈ losing) (hg : good code = true) :
    (pairData code).Holds (Secant.reference (Filters.word 10 code))
      (priceL code) (priceK code) (lam code) :=
  ⟨Secant.Order20.box_holds hc, fun _ _ _ => QI.holds_point _,
    fun _ _ _ => QI.holds_point _, fun _ => QI.holds_point _, (ready_inputs hg).2⟩

theorem covers {code : ℕ} (hc : code ∈ losing) (hg : good code = true) :
    (inputs code).Covers (Secant.reference (Filters.word 10 code))
      (priceL code) (priceK code) := by
  apply Fixed.Digits.covers (ready_inputs hg).1
  · intro i
    simpa only [Secant.Order20.scale, Nat.cast_ofNat, inputs] using Secant.Order20.reference_near hc i
  · intro i j
    simp only [priceL, Secant.Order20.L, inputs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Int.cast_natCast]
  · intro i j
    simp only [priceK, Secant.Order20.K, inputs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Int.cast_natCast]

theorem negative_of_test {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 10 code))) - t ≤ (gap code : ℝ))
    (hg : good code = true) (h : test code 0 41 = true) :
    NegDef (Secant.losingMatrix (Filters.word 10 code) (Secant.reference (Filters.word 10 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  Fixed.Digits.negative (m := 10) (X := Layer20.table) (C := Order20.centers code)
    (A := inputs code) (B := pairData code) (b := transverse code) (g := gap code)
    (Filters.word 10 code) (Order20.verified hc) Frame20.checked ready Layer20.good
    (Fixed.valid_round (Secant.Order20.transBox_holds code))
    (pair_holds hc hg) (covers hc hg) ht h

end Erdos1045.SecantMatrix.Loser20
