module

public import Diameter.Defs
public import Diameter.SecantFamily12
public import Diameter.SecantLift
public import Diameter.StationaryOrder12
public import Diameter.StationaryBoxes
import Diameter.BuildAfterStationaryOrder34

/-!
# Secant prices at the isolated 12-point root
-/

@[expose] public section

namespace Erdos1045.Secant.Order12

open Price Stationary

def checkRegular : Bool :=
  (List.finRange 12).all fun i ↦
    withinVertex scale (W i) (CQI.cisPi (Grid.q i) 48)

def checkRoot : Bool :=
  (List.finRange 12).all fun i ↦
    withinVertex scale (Z 12 i) (Grid.vertexBox Stationary.Order12.center i)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem regular_checked : checkRegular = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem root_checked : checkRoot = true := by decide +kernel

theorem regular_near (i : Fin 12) : (W i).Near (scale * grid i) 1 := by
  rw [grid_eq_regular]
  exact withinVertex_sound (List.all_eq_true.mp regular_checked i (List.mem_finRange _))
    (Grid.holds_regular i 48)

theorem root_near (i : Fin 12) :
    (Z 12 i).Near (scale * points Stationary.Order12.root i) 1 :=
  withinVertex_sound (List.all_eq_true.mp root_checked i (List.mem_finRange _))
    (Grid.holds_vertexBox Stationary.Order12.root_mem i)

/-- All 66 tests hold for the actual root, including denominator and angle margins. -/
theorem root_prices :
    PairTests grid (points Stationary.Order12.root) (fun i j ↦ (B i j : ℝ))
      (fun i j ↦ (U i j : ℝ)) (fun i j ↦ (L 12 i j : ℝ)) (fun i j ↦ (K 12 i j : ℝ)) :=
  pairTests checked12 root_near regular_near

end Erdos1045.Secant.Order12
