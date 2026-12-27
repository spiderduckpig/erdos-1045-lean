module

public import Diameter.BaseGreenF
public import Diameter.BaseGreenGrid

/-!
# Interior error of the finite Green kernel

The homogeneous term uses the normalization estimate. For the singular
term the rising and falling variations are kept separate. A final half
interval can only increase the sum relative to the trapezoid rule.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset Trapezoid

variable {m j : ℕ}

namespace Trap

theorem F_correction (hm : 64 ≤ m) {t : ℝ} (ht : t ∈ Set.Ioc 0 L)
    (ht' : t ≤ b m * h m) :
    0 ≤ correction m * F t (b m * h m) ∧
    correction m * F t (b m * h m) ≤ 1.001 * b m ^ 2 / 8 * cos t := by
  have hcos := cos_nonneg ⟨ht.1.le,ht.2⟩
  have H := F_sandwich ht ⟨ht', (last_lt hm).le⟩
  refine ⟨mul_nonneg (correction_nonneg hm) H.1,
    (mul_le_mul_of_nonneg_left H.2 (correction_nonneg hm)).trans ?_⟩
  unfold correction
  rcases final_cases hm with h | h
  · rw [h, sub_self, zero_div, zero_mul]
    exact mul_nonneg (by positivity) hcos
  · have he : cot (b m * ↑(Green.h m)) = tan (a m) := by
      rw [show b m * ↑(Green.h m) = π/2 - a m by unfold L at h; linarith,
        cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub, tan_eq_sin_div_cos]
    rw [h, he, b_eq]
    have hi := mul_le_mul_of_nonneg_left (tan_le hm) (mul_nonneg (a_pos hm).le hcos)
    linarith only [hi]

def sumF (m j : ℕ) := ∑ k ∈ Icc j (h m), F (b m * j) (b m * k)

def residual (m j : ℕ) :=
  b m * sumF m j - (2 * K (b m * j) + cos (b m * j) * log 2)

theorem residual_bounds (hm : 64 ≤ m) (hj : 1 ≤ j) (hj' : j ≤ h m) :
    -(b m ^ 2 / 8) * (cos (b m * j) * (2 + 28 * cot (b m * j) ^ 2 / 27)) ≤ residual m j ∧
    residual m j ≤ b m ^ 2 / 8 * (cos (b m * j) * cot (b m * j) ^ 2 / 27) +
      1.001 * b m ^ 2 / 8 * cos (b m * j) := by
  have ht := site_mem hm hj hj'
  have ho : b m * j ∈ Set.Ioc 0 L := ⟨ht.1,ht.2.le⟩
  have hs := (F_control ho).end_bounds (b_pos hm).le hj' (last_lt hm).le (last_le hm)
    (F_right _)
  rw [Between, fall_diff ho, rise_diff ho, F_left ho, integral_F ho] at hs
  have hc := F_correction hm ho (site_le (b_pos hm).le hj')
  unfold correction at hc
  unfold residual sumF
  constructor <;> linarith only [hs.1,hs.2,hc.1,hc.2]

theorem err_repr (hm : 64 ≤ m) (hf : Formula m) (hj : 1 ≤ j) (hj' : j ≤ h m) :
    err m j = (D m / scale m + 1/2 * log 2) * cos (b m * j) + residual m j / 2 := by
  have htan : tan (a m) / scale m = b m / 2 := by
    rw [scale, b_eq]
    have ht := (tan_pos hm).ne'
    have ha := (a_pos hm).ne'
    field_simp
  rw [err, hf j (by omega), max_eq_right hj, add_div, mul_div_right_comm,
    mul_div_right_comm (tan (a m)), htan, residual, sumF]
  ring

end Trap

open Trap in
/-- Estimate (D), for every grid site strictly inside the quarter period. -/
theorem bounds_of_formula (hm : 64 ≤ m) (hf : Formula m) : Bounds m := by
  intro j hj hj'
  have hc := (cos_pos (site_mem hm hj hj')).le
  have hl := mul_le_mul_of_nonneg_right (D_bounds hm).1 hc
  have hu := mul_le_mul_of_nonneg_right (D_bounds hm).2 hc
  have hs := residual_bounds hm hj hj'
  rw [err_repr hm hf hj hj']
  constructor
  · linarith only [hl, hs.1]
  · linarith only [hu, hs.2, mul_nonneg (sq_nonneg (b m)) hc]

end Erdos1045.Box.Green
