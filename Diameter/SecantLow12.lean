module

public import Diameter.Defs
public import Diameter.MatrixRoot12
public import Diameter.MatrixLoser12
public import Diameter.SecantGap12
public import Diameter.SecantWinner12
public import Diameter.StationaryTrial12
public import Diameter.WordSecant

/-!
# All secant comparisons for matched words of order 12

The canonical word is compared at its stationary root. The other
representatives are excluded using the value at that feasible root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order12

open Stationary.Order12 (root)
open SecantMatrix.Loser12 (lam)

theorem winner :
    Winner (Word.canonical 6) root (priceL 12) (priceK 12) capAngle capLength
      tau delta 0.02 0.10 :=
  winner_of_negative SecantMatrix.Root12.negative

theorem exclusion {code : ℕ} (hc : code ∈ losing) :
    Exclusion (Filters.word 6 code) (reference (Filters.word 6 code))
      (priceL code) (priceK code) capAngle capLength (lam code) target tau delta :=
  exclusion_of_negative hc (SecantMatrix.Loser12.negative hc (gap_le hc))

theorem loser {code : ℕ} (hc : code ∈ losing) :
    Word.Loser (Filters.word 6 code) capAngle capLength tau delta := by
  obtain ⟨z, hf, ht⟩ := Stationary.Order12.trial_exp
  exact ⟨_, _, _, _, _, z, exclusion hc, hf, ht⟩

end Erdos1045.Secant.Order12
