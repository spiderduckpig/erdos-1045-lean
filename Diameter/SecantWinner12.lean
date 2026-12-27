module

public import Diameter.Defs
public import Diameter.SecantRootPrices12
public import Diameter.SecantComparison
public import Diameter.StationaryAngles12
import Diameter.BuildAfterStationaryTrial12

/-!
# Comparison at the isolated root of order 12
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Order12

open Stationary.Order12 (root)

def rootMatrix :=
  winningMatrix (Word.canonical 6) root (priceL 12) (priceK 12) tau delta 0.02 0.10

def Region (s : Fin 12 → Bool) (z : Fin 12 → ℂ) : Prop :=
  Localized (m := 6) s grid mid z tau delta capAngle capLength

theorem winner_of_negative (hn : SecantMatrix.NegDef rootMatrix) :
    Winner (Word.canonical 6) root (priceL 12) (priceK 12) capAngle capLength
      tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order12.canonical.2.1, Stationary.Order12.canonical.1,
    root_prices, Stationary.Order12.rotations, ?_, ?_, by norm_num,
    Stationary.Order12.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order12.edges_eq]
    exact Stationary.Order12.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order12
