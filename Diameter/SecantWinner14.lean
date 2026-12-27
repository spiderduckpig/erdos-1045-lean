module

public import Diameter.Defs
public import Diameter.SecantRootPrices14
public import Diameter.SecantComparison
public import Diameter.StationaryAngles14
import Diameter.BuildAfterStationaryTrial14

/-!
# Comparison at the isolated root of order 14
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Order14

open Stationary.Order14 (root)

def rootMatrix :=
  winningMatrix (Word.canonical 7) root (priceL 28) (priceK 28) tau delta 0.02 0.10

def Region (s : Fin 14 → Bool) (z : Fin 14 → ℂ) : Prop :=
  Localized (m := 7) s grid mid z tau delta capAngle capLength

theorem winner_of_negative (hn : SecantMatrix.NegDef rootMatrix) :
    Winner (Word.canonical 7) root (priceL 28) (priceK 28) capAngle capLength
      tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order14.canonical.2.1, Stationary.Order14.canonical.1,
    root_prices, Stationary.Order14.rotations, ?_, ?_, by norm_num,
    Stationary.Order14.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order14.edges_eq]
    exact Stationary.Order14.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order14
