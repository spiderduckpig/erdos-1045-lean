module

public import Diameter.StationaryBalance
public import Diameter.StationarySelected
public import Diameter.WordGauge
import Diameter.BuildAfterSecantCenters

/-! # Orientation and vanishing gauge multipliers of the selected reference -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

open Complex Finset
open scoped ComplexConjugate

variable {n m : ℕ} [NeZero m] {e : Edges n} {y : State n}

theorem gauge_of_correlation (hy : kkt e (regular n) y = 0)
    (ho : 0 < (Word.correlation (points y)).re) : Word.Gauge (points y) := by
  refine ⟨sum_points_eq_zero hy, ?_, ho⟩
  rw [Word.correlation, im_sum]
  exact rotation_eq_zero hy

theorem balance_of_correlation (hy : kkt e (regular n) y = 0)
    (ho : 0 < (Word.correlation (points y)).re) (x : Fin n → ℂ) :
    Secant.linear (points y) x = Secant.contactLinear (points y) x e (weights y) := by
  rw [Word.correlation, re_sum] at ho
  exact balance hy ho x

namespace Selected

variable (r : Selected m)

theorem correlation_pos : 0 < (Word.correlation (points r.root)).re := by
  rw [Word.correlation_half, re_sum]
  apply sum_pos
  · intro i hi
    let j : Fin m := ⟨i.val, (Word.mem_firstHalf i).mp hi⟩
    have h := r.rotations.theta j
    rw [Secant.grid_eq_regular] at h
    have he : Word.diagonal (points r.root) i * conj (regular (2*m) i) =
        2 * Secant.matched (regular (2*m)) (points r.root) j := by
      rw [Secant.matched, Secant.diameter, show Secant.slot j = i from rfl, Word.diagonal]
      ring
    have hc : 0 < Real.cos 0.02 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    rw [he, two_mul, add_re]
    exact add_pos (hc.trans_le h) (hc.trans_le h)
  · exact ⟨0, (Word.mem_firstHalf _).mpr (by simpa using NeZero.pos m)⟩

theorem gauge : Word.Gauge (points r.root) :=
  gauge_of_correlation r.stationary r.correlation_pos

theorem gauges_eq_zero : gauges r.root = 0 := by
  have h := r.correlation_pos
  rw [Word.correlation, re_sum] at h
  exact gauges_zero r.stationary h

theorem linear (x : Fin (2*m) → ℂ) :
    Secant.linear (points r.root) x =
      Secant.contactLinear (points r.root) x (Word.endpoints (Word.canonical m)) (weights r.root) :=
  balance_of_correlation r.stationary r.correlation_pos x

theorem total_weight :
    ∑ k, weights r.root k = (((2*m) * (2*m-1) / 2 : ℕ) : ℝ) :=
  sum_weights r.stationary r.injective

end Selected
end Erdos1045.Stationary
