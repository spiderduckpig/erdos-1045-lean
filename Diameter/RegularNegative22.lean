module

public import Diameter.Defs
public import Diameter.MatrixLoser22
public import Diameter.MatrixRoot22
public import Diameter.SecantGap22
public import Diameter.SecantRootPrices22
import Diameter.BuildAfterMatrixRoot106

/-!
# Exact quadratic comparison tests at order 22

The logarithmic gap estimate fixes the target of the negative definite
form. A feasible ordered product reaches that target.
-/

@[expose] public section

namespace Erdos1045.Secant.Order22

open Stationary.Order22 (root)
open SecantMatrix.Loser22 (lam)

noncomputable def form (code : ℕ) :=
  losingMatrix (Filters.word 11 code) (reference (Filters.word 11 code))
    (priceL code) (priceK code) (lam code) target tau delta

theorem negative {code : ℕ} (hc : code ∈ losing) : SecantMatrix.NegDef (form code) :=
  SecantMatrix.Loser22.negative hc (gap_le hc)

theorem exclusion {code : ℕ} (hc : code ∈ losing) :
    Exclusion (Filters.word 11 code) (reference (Filters.word 11 code))
      (priceL code) (priceK code) Price.Family.B Price.Family.U (lam code) target tau delta :=
  exclusion_of_negative hc (negative hc)

theorem winner :
    Winner (Word.canonical 11) root (priceL 112) (priceK 112)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 :=
  winner_of_negative SecantMatrix.Root22.negative

end Erdos1045.Secant.Order22
