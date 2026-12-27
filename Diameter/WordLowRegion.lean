module

public import Diameter.WordLowAngles
public import Diameter.IntervalLowCaps
public import Diameter.ConvexLowCaps
public import Diameter.FourierLowCaps
import Diameter.BuildAfterStationarySelected42

/-!
# The secant comparison region for ordered optimal realizations
-/

@[expose] public section

namespace Erdos1045.Word.Low

open Secant

theorem region {m : ℕ} [NeZero m] {B U : PairArray (2 * m)}
    (hn : 2 * m = 12 ∨ 2 * m = 14)
    (hB : ∀ i j, j < i → B i j = (angle (2 * m) (layer i j) : ℝ))
    (hU : ∀ i j, j < i → U i j = (length (2 * m) (layer i j) : ℝ)) :
    Region m B U (row (2 * m)).tau (row (2 * m)).delta :=
  region_of_bounds hn
    (fun ho hi hc hd he => bound_rotations (bounds hn) (by omega) ho hi hc hd he)
    (fun hx hU => edge_cap hn hx hU)
    (fun ho hg hz => Cone.Low.budgets hn ho hg hz)
    (fun {z} hz he {k} hk hk' => length_cap (z := z) (k := k) hn hz he hk hk')
    (fun {z} ho hg hz {k} hk hk' => Cone.Low.middle (z := z) (k := k) hn ho hg hz hk hk')
    hB hU

end Erdos1045.Word.Low
