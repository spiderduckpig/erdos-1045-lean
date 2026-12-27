module

public import Diameter.Defs
public import Diameter.SecantCheck16
public import Diameter.SecantLift
public import Diameter.StationaryOrder16
public import Diameter.StationaryBoxes
import Diameter.BuildAfterMatrixFrame74

/-!
# Secant prices at the isolated sixteen-point root
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Price Stationary

def checkRegular : Bool :=
  (List.finRange 16).all fun i ↦
    withinVertex scale (W i) (CQI.cisPi (Grid.q i) 48)

def checkRoot : Bool :=
  (List.finRange 16).all fun i ↦
    withinVertex scale (Z 24 i) (Grid.vertexBox Stationary.Order16.center i)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem regular_checked : checkRegular = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem root_checked : checkRoot = true := by decide +kernel

theorem regular_near (i : Fin 16) : (W i).Near (scale * grid i) 1 := by
  rw [grid_eq_regular]
  exact withinVertex_sound (List.all_eq_true.mp regular_checked i (List.mem_finRange _))
    (Grid.holds_regular i 48)

theorem root_near (i : Fin 16) :
    (Z 24 i).Near (scale * points Stationary.Order16.root i) 1 :=
  withinVertex_sound (List.all_eq_true.mp root_checked i (List.mem_finRange _))
    (Grid.holds_vertexBox Stationary.Order16.root_mem i)

/-- All 120 tests hold for the actual root, including denominator and angle margins. -/
theorem root_prices :
    PairTests grid (points Stationary.Order16.root) (fun i j ↦ (B i j : ℝ))
      (fun i j ↦ (U i j : ℝ)) (fun i j ↦ (L 24 i j : ℝ)) (fun i j ↦ (K 24 i j : ℝ)) :=
  pairTests checked24 root_near regular_near

end Erdos1045.Secant.Order16
