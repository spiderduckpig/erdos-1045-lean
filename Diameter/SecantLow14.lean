module

public import Diameter.Defs
public import Diameter.MatrixRoot14
public import Diameter.MatrixLoser14
public import Diameter.SecantGap14
public import Diameter.SecantWinner14
public import Diameter.StationaryTrial14
public import Diameter.WordSecant
import Diameter.BuildAfterStationarySelected36

/-!
# All secant comparisons for matched words of order 14

The canonical word is compared at its stationary root. The other
representatives are excluded using the value at that feasible root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order14

open Stationary.Order14 (root)
open SecantMatrix.Loser14 (lam)

theorem winner :
    Winner (Word.canonical 7) root (priceL 28) (priceK 28) capAngle capLength
      tau delta 0.02 0.10 :=
  winner_of_negative SecantMatrix.Root14.negative

theorem exclusion {code : ℕ} (hc : code ∈ losing) :
    Exclusion (Filters.word 7 code) (reference (Filters.word 7 code))
      (priceL code) (priceK code) capAngle capLength (lam code) target tau delta :=
  exclusion_of_negative hc (SecantMatrix.Loser14.negative hc (gap_le hc))

theorem loser {code : ℕ} (hc : code ∈ losing) :
    Word.Loser (Filters.word 7 code) capAngle capLength tau delta := by
  obtain ⟨z, hf, ht⟩ := Stationary.Order14.trial_exp
  exact ⟨_, _, _, _, _, z, exclusion hc, hf, ht⟩

end Erdos1045.Secant.Order14
