module

public import Diameter.Defs
public import Diameter.SecantRootPrices16
public import Diameter.SecantComparison
public import Diameter.StationaryAngles16
import Diameter.BuildAfterConvexDirectionMoments

/-!
# Comparison at the isolated root of order sixteen
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Order16

open Stationary.Order16 (root)

def priceL (code : ℕ) (i j : Fin 16) : ℝ := L code i j
def priceK (code : ℕ) (i j : Fin 16) : ℝ := K code i j
def capAngle (i j : Fin 16) : ℝ := B i j
def capLength (i j : Fin 16) : ℝ := U i j

def rootMatrix :=
  winningMatrix (Word.canonical 8) root (priceL 24) (priceK 24) tau delta 0.02 0.10

def Region (s : Fin 16 → Bool) (z : Fin 16 → ℂ) : Prop :=
  Localized (m := 8) s grid mid z tau delta capAngle capLength

theorem winner_of_negative (hn : SecantMatrix.NegDef rootMatrix) :
    Winner (Word.canonical 8) root (priceL 24) (priceK 24) capAngle capLength
      tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order16.canonical.2.1, Stationary.Order16.canonical.1,
    root_prices, Stationary.Order16.rotations, ?_, ?_, by norm_num,
    Stationary.Order16.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order16.edges_eq]
    exact Stationary.Order16.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order16
