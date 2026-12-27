module

public import Diameter.Defs
public import Diameter.SecantFamily14
public import Diameter.SecantLift
public import Diameter.StationaryOrder14
public import Diameter.StationaryBoxes
import Diameter.BuildAfterMatrixRoot54Gram

/-!
# Secant prices at the isolated 14-point root
-/

@[expose] public section

namespace Erdos1045.Secant.Order14

open Price Stationary

def checkRegular : Bool :=
  (List.finRange 14).all fun i ↦
    withinVertex scale (W i) (CQI.cisPi (Grid.q i) 48)

def checkRoot : Bool :=
  (List.finRange 14).all fun i ↦
    withinVertex scale (Z 28 i) (Grid.vertexBox Stationary.Order14.center i)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem regular_checked : checkRegular = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem root_checked : checkRoot = true := by decide +kernel

theorem regular_near (i : Fin 14) : (W i).Near (scale * grid i) 1 := by
  rw [grid_eq_regular]
  exact withinVertex_sound (List.all_eq_true.mp regular_checked i (List.mem_finRange _))
    (Grid.holds_regular i 48)

theorem root_near (i : Fin 14) :
    (Z 28 i).Near (scale * points Stationary.Order14.root i) 1 :=
  withinVertex_sound (List.all_eq_true.mp root_checked i (List.mem_finRange _))
    (Grid.holds_vertexBox Stationary.Order14.root_mem i)

/-- All 91 tests hold for the actual root, including denominator and angle margins. -/
theorem root_prices :
    PairTests grid (points Stationary.Order14.root) (fun i j ↦ (B i j : ℝ))
      (fun i j ↦ (U i j : ℝ)) (fun i j ↦ (L 28 i j : ℝ)) (fun i j ↦ (K 28 i j : ℝ)) :=
  pairTests checked28 root_near regular_near

end Erdos1045.Secant.Order14
