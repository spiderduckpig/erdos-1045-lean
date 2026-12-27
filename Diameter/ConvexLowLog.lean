module

public import Diameter.SmallLower
public import Diameter.ConvexLowData
public import Diameter.ConeField

@[expose] public section

namespace Erdos1045.Cone.Low

theorem lower12 (z : Fin 12 → ℂ) (hz : Optimal z) :
    (mu 12 : ℝ) / 100000 ≤ logRatio z := by
  have h := Small.log_lower_12 hz
  rw [Real.log_div hz.Δ_pos.ne' (by positivity)] at h
  apply le_trans _ h.le
  norm_num [mu]

theorem lower14 (z : Fin 14 → ℂ) (hz : Optimal z) :
    (mu 14 : ℝ) / 100000 ≤ logRatio z := by
  have h := Small.log_lower_14 hz
  rw [Real.log_div hz.Δ_pos.ne' (by positivity)] at h
  apply le_trans _ h.le
  norm_num [mu]

end Erdos1045.Cone.Low

