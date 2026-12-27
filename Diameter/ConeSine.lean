module

public import Diameter.ConeControl
import Diameter.BuildAfterConeReal

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

private theorem sine_cost {c : ℂ} (hc : 0.47 ≤ ‖c‖) (k : ℕ) :
    0.47 * (sin c.arg ^ 2 / (k:ℝ)^2) ≤
      2 * cutWeight k * (‖c‖ - c.re) + (2/169) * (‖c‖ - c.re) := by
  have h : sin c.arg ^ 2 ≤ 2 * (1 - cos c.arg) := by
    linarith only [sin_sq_add_cos_sq c.arg, sq_nonneg (1 - cos c.arg)]
  have h₁ : 0.47 * sin c.arg ^ 2 ≤ 2 * (‖c‖ - c.re) := by
    have ht := mul_le_mul_of_nonneg_left h (norm_nonneg c)
    have he := Complex.norm_mul_cos_arg c
    linarith only [ht, he, mul_le_mul_of_nonneg_right hc (sq_nonneg (sin c.arg))]
  have h₂ : 1 / (k:ℝ)^2 ≤ cutWeight k + 1/169 := by
    unfold cutWeight
    split
    · linarith
    · rename_i he
      have hk : (13:ℝ) ≤ k := by exact_mod_cast (show 13 ≤ k by omega)
      rw [zero_add]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith only [(sq_le_sq₀ (by norm_num) ((by norm_num : (0:ℝ) ≤ 13).trans hk)).mpr hk])
  rw [div_eq_mul_inv, ← mul_assoc, ← one_div]
  refine le_trans (mul_le_mul h₁ h₂ (by positivity) (mul_nonneg zero_le_two
    (sub_nonneg.mpr (Complex.re_le_norm _)))) ?_
  exact le_of_eq (by ring)

theorem sineSum_bound (hn : 128 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z)
    (hr : RadiusBounds z) :
    sineSum z ≤ (2 * (1.645 * edgeAngle z / 128 + 0.012 * totalEntropy z) +
      angularTotal z / 169) * 100 / 47 := by
  have h (k : ℕ) (hk : k ∈ layers n) :
      0.47 * (weight n k * ∑ i, sin (ratio z k i).arg ^ 2 / (k:ℝ)^2) ≤
        2 * (weighted n cutWeight k * angular z k) + 2/169 * (weight n k * angular z k) := by
    have hs := sum_le_sum (s := univ) fun i _ => sine_cost (hr k hk i).1 k
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    unfold weighted angular
    linarith only [mul_le_mul_of_nonneg_left hs (weight_pos n k).le]
  have hs := sum_le_sum h
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have ht := cut_transfer hn ho hi
  unfold Transfer at ht
  unfold sineSum angularTotal
  linarith only [hs, ht]

end Erdos1045.Cone
