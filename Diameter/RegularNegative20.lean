module

public import Diameter.Defs
public import Diameter.MatrixLoser20
public import Diameter.MatrixRoot20
public import Diameter.SecantGap20
public import Diameter.SecantRootPrices20
import Diameter.BuildAfterMatrixRoot98

/-!
# Exact quadratic comparison tests at order 20

The logarithmic gap estimate fixes the target of the negative definite
form. A feasible ordered product reaches that target.
-/

@[expose] public section

namespace Erdos1045.Secant.Order20

open Stationary.Order20 (root)
open SecantMatrix.Loser20 (lam)

noncomputable def form (code : ℕ) :=
  losingMatrix (Filters.word 10 code) (reference (Filters.word 10 code))
    (priceL code) (priceK code) (lam code) target tau delta

theorem negative {code : ℕ} (hc : code ∈ losing) : SecantMatrix.NegDef (form code) :=
  SecantMatrix.Loser20.negative hc (gap_le hc)

theorem exclusion {code : ℕ} (hc : code ∈ losing) :
    Exclusion (Filters.word 10 code) (reference (Filters.word 10 code))
      (priceL code) (priceK code) Price.Family.B Price.Family.U (lam code) target tau delta :=
  exclusion_of_negative hc (negative hc)

theorem winner :
    Winner (Word.canonical 10) root (priceL 56) (priceK 56)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 :=
  winner_of_negative SecantMatrix.Root20.negative

end Erdos1045.Secant.Order20
