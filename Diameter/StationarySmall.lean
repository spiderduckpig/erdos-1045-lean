module

public import Diameter.StationaryBalance
public import Diameter.StationaryBoxes
public import Diameter.StationaryValue8
public import Diameter.StationaryValue10
public import Diameter.StationaryValue12
public import Diameter.StationaryValue14
import Diameter.BuildGroup0377

/-! # Unrestricted first variations at the small stationary roots -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

open Metric
open scoped ComplexConjugate

namespace Grid

variable {n : ℕ} {Y : Input n} {x : State n}

def checkAlignment (Y : Input n) : Bool :=
  onFin fun i => decide (0 < ((vertexBox Y i * (CQI.cisPi (q i) 32).conj).re.lo))

theorem positive_alignment [NeZero n] (hx : x ∈ closedBall (decode Y) radius)
    (h : checkAlignment Y = true) :
    0 < ∑ i, (points x i * conj (regular n i)).re := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact ((holds_vertexBox hx i).mul (holds_regular i 32).conj).1.pos
    (of_decide_eq_true (onFin_sound h i))

end Grid

namespace Order8

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem positive_alignment : 0 < ∑ i, (points root i * conj (regular 8 i)).re :=
  Grid.positive_alignment root_mem (by decide +kernel)

theorem gauge_multipliers : gauges root = 0 := gauges_zero stationary positive_alignment

theorem linear (x : Fin 8 → ℂ) :
    Secant.linear (points root) x = Secant.contactLinear (points root) x edges (weights root) :=
  balance stationary positive_alignment x

theorem total_weight : ∑ k, weights root k = 28 := by
  have h := sum_weights stationary canonical.2.1
  norm_num at h
  exact h

theorem multipliers_pos (k : Fin 8) : 0 < weights root k :=
  Grid.weights_positive root_mem (by decide +kernel) k

end Order8

namespace Order10

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem positive_alignment : 0 < ∑ i, (points root i * conj (regular 10 i)).re :=
  Grid.positive_alignment root_mem (by decide +kernel)

theorem gauge_multipliers : gauges root = 0 := gauges_zero stationary positive_alignment

theorem linear (x : Fin 10 → ℂ) :
    Secant.linear (points root) x = Secant.contactLinear (points root) x edges (weights root) :=
  balance stationary positive_alignment x

theorem total_weight : ∑ k, weights root k = 45 := by
  have h := sum_weights stationary canonical.2.1
  norm_num at h
  exact h

theorem multipliers_pos (k : Fin 10) : 0 < weights root k :=
  Grid.weights_positive root_mem (by decide +kernel) k

end Order10

namespace Order12

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem positive_alignment : 0 < ∑ i, (points root i * conj (regular 12 i)).re :=
  Grid.positive_alignment root_mem (by decide +kernel)

theorem gauge_multipliers : gauges root = 0 := gauges_zero stationary positive_alignment

theorem linear (x : Fin 12 → ℂ) :
    Secant.linear (points root) x = Secant.contactLinear (points root) x edges (weights root) :=
  balance stationary positive_alignment x

theorem total_weight : ∑ k, weights root k = 66 := by
  have h := sum_weights stationary canonical.2.1
  norm_num at h
  exact h

theorem multipliers_pos (k : Fin 12) : 0 < weights root k :=
  Grid.weights_positive root_mem (by decide +kernel) k

end Order12

namespace Order14

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem positive_alignment : 0 < ∑ i, (points root i * conj (regular 14 i)).re :=
  Grid.positive_alignment root_mem (by decide +kernel)

theorem gauge_multipliers : gauges root = 0 := gauges_zero stationary positive_alignment

theorem linear (x : Fin 14 → ℂ) :
    Secant.linear (points root) x = Secant.contactLinear (points root) x edges (weights root) :=
  balance stationary positive_alignment x

theorem total_weight : ∑ k, weights root k = 91 := by
  have h := sum_weights stationary canonical.2.1
  norm_num at h
  exact h

theorem multipliers_pos (k : Fin 14) : 0 < weights root k :=
  Grid.weights_positive root_mem (by decide +kernel) k

end Order14

end Erdos1045.Stationary
