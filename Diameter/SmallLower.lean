module

public import Diameter.Base
public import Diameter.StationaryValue8
public import Diameter.StationaryValue10
public import Diameter.StationaryValue12
public import Diameter.StationaryValue14
import Diameter.BuildAfterSecantWinner14

@[expose] public section

noncomputable section

namespace Erdos1045.Small

open Stationary

theorem log_trial {n : ℕ} {z w : Fin n → ℂ} (hz : Optimal z) (hw : Feasible w)
    (hi : Function.Injective w) :
    Real.log (Δ w / (n:ℝ)^n) ≤ Real.log (Δ z / (n:ℝ)^n) := by
  have hn : 0 < (n:ℝ)^n := by
    cases n with
    | zero => simp
    | succ n => positivity
  exact Real.log_le_log (div_pos (Δ_pos_iff.mpr hi) hn)
    (div_le_div_of_nonneg_right (hz.maximal hw) hn.le)

theorem log_lower_8 {z : Fin 8 → ℂ} (hz : Optimal z) :
    22352096026076852617 / 10^20 < Real.log (Δ z / (8:ℝ)^8) := by
  have h := Order8.value_bounds.1.trans_le
    (log_trial hz Order8.canonical.1 Order8.canonical.2.1)
  norm_num [Order8.target] at h ⊢
  exact h

theorem M_lower_8 :
    22352096026076852617 / 10^20 < Real.log (M 8 / (8:ℝ)^8) := by
  obtain ⟨z,hz⟩ := exists_optimal 8
  exact hz.2 ▸ log_lower_8 hz

theorem log_lower_10 {z : Fin 10 → ℂ} (hz : Optimal z) :
    22474582660431496137 / 10^20 < Real.log (Δ z / (10:ℝ)^10) := by
  have h := Order10.value_bounds.1.trans_le
    (log_trial hz Order10.canonical.1 Order10.canonical.2.1)
  norm_num [Order10.target] at h ⊢
  exact h

theorem M_lower_10 :
    22474582660431496137 / 10^20 < Real.log (M 10 / (10:ℝ)^10) := by
  obtain ⟨z,hz⟩ := exists_optimal 10
  exact hz.2 ▸ log_lower_10 hz

theorem log_lower_12 {z : Fin 12 → ℂ} (hz : Optimal z) :
    25474947068830149339 / 10^20 < Real.log (Δ z / (12:ℝ)^12) := by
  have h := Order12.value_bounds.1.trans_le
    (log_trial hz Order12.canonical.1 Order12.canonical.2.1)
  norm_num [Order12.target] at h ⊢
  exact h

theorem M_lower_12 :
    25474947068830149339 / 10^20 < Real.log (M 12 / (12:ℝ)^12) := by
  obtain ⟨z,hz⟩ := exists_optimal 12
  exact hz.2 ▸ log_lower_12 hz

theorem log_lower_14 {z : Fin 14 → ℂ} (hz : Optimal z) :
    23589097319761237642 / 10^20 < Real.log (Δ z / (14:ℝ)^14) := by
  have h := Order14.value_bounds.1.trans_le
    (log_trial hz Order14.canonical.1 Order14.canonical.2.1)
  norm_num [Order14.target] at h ⊢
  exact h

theorem M_lower_14 :
    23589097319761237642 / 10^20 < Real.log (M 14 / (14:ℝ)^14) := by
  obtain ⟨z,hz⟩ := exists_optimal 14
  exact hz.2 ▸ log_lower_14 hz

end Erdos1045.Small
