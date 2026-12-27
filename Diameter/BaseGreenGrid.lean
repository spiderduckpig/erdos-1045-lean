module

public import Diameter.BaseGreenCot
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildGroup0294

/-!
# Quarter-period grids and the coefficient of the homogeneous solution
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Trap

open Real Trapezoid

variable {m i : ℕ}

theorem m_pos (hm : 64 ≤ m) : 0 < (m : ℝ) := by
  exact_mod_cast (show 0 < m by omega)

theorem a_pos (hm : 64 ≤ m) : 0 < a m := by
  have h := m_pos hm
  unfold a
  push_cast
  positivity

theorem b_pos (hm : 64 ≤ m) : 0 < b m := div_pos pi_pos (m_pos hm)

theorem b_eq (m : ℕ) : b m = 2 * a m := by
  unfold a b
  push_cast
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ two_ne_zero]

theorem b_mul (hm : 64 ≤ m) : b m * m = π := div_mul_cancel₀ _ (m_pos hm).ne'

theorem a_small (hm : 64 ≤ m) : a m ≤ 1/40 := by
  have hm' : (64 : ℝ) ≤ m := by exact_mod_cast hm
  unfold a
  push_cast
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * m)]
  linarith [pi_lt_d2]

theorem a_lt_L (hm : 64 ≤ m) : a m < L := by
  unfold L
  linarith [a_small hm, pi_gt_three]

theorem tan_pos (hm : 64 ≤ m) : 0 < tan (a m) :=
  tan_pos_of_pos_of_lt_pi_div_two (a_pos hm) (a_lt_L hm)

theorem tan_le (hm : 64 ≤ m) : tan (a m) ≤ 1.001 * a m := by
  have ha := a_pos hm
  have hc := cos_pos ⟨ha, a_lt_L hm⟩
  rw [tan_eq_sin_div_cos, div_le_iff₀ hc]
  refine (sin_le ha.le).trans ?_
  rw [mul_comm (1.001 : ℝ), mul_assoc]
  apply le_mul_of_one_le_right ha.le
  have hsq := pow_le_pow_left₀ ha.le (a_small hm) 2
  linarith [one_sub_sq_div_two_le_cos (x := a m)]

theorem one_le_h (hm : 64 ≤ m) : 1 ≤ h m := by unfold h; omega

/-- The final subinterval is one full step or exactly half a step. -/
theorem final_cases (hm : 64 ≤ m) :
    L - b m * h m = b m ∨ L - b m * h m = a m := by
  have hc : 2 * h m + 2 = m ∨ 2 * h m + 1 = m := by unfold h; omega
  rcases hc with he | he
  · left
    have h' : 2 * (h m : ℝ) + 2 = m := by exact_mod_cast he
    unfold L
    linarith [congrArg (b m * ·) h', b_mul hm]
  · right
    have h' : 2 * (h m : ℝ) + 1 = m := by exact_mod_cast he
    unfold L
    linarith [congrArg (b m * ·) h', b_mul hm, b_eq m]

theorem last_lt (hm : 64 ≤ m) : b m * h m < L := by
  rcases final_cases hm with h | h <;> linarith [a_pos hm, b_pos hm]

theorem last_le (hm : 64 ≤ m) : L - b m * h m ≤ b m := by
  rcases final_cases hm with h | h <;> linarith [a_pos hm, b_eq m]

theorem site_mem (hm : 64 ≤ m) (hi : 1 ≤ i) (hit : i ≤ h m) :
    b m * i ∈ Set.Ioo 0 L := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  exact ⟨mul_pos (b_pos hm) hi', (site_le (b_pos hm).le hit).trans_lt (last_lt hm)⟩

def correction (m : ℕ) : ℝ := (b m - (L - b m * h m))/2

theorem correction_nonneg (hm : 64 ≤ m) : 0 ≤ correction m :=
  div_nonneg (sub_nonneg.mpr (last_le hm)) zero_le_two

theorem X_upper {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    X x ≤ L * (L-x) := by
  have H := X_control.restrict hx.1.le le_rfl
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope X (fun t => 0 - slopeLoss t)
    hx.2 H.cont H.deriv
  have hle := slopeLoss_mono ⟨hx.1.le.trans hc.1.le, hc.2.le⟩ ⟨L_pos.le, le_rfl⟩ hc.2.le
  rw [slopeLoss_L] at hle
  rw [X_L, eq_div_iff (sub_pos.mpr hx.2).ne'] at he
  linarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hx.2.le)]

theorem X_correction (hm : 64 ≤ m) :
    0 ≤ correction m * X (b m * h m) ∧
      correction m * X (b m * h m) ≤ b m ^ 2 / 8 * L := by
  have ht := site_mem hm (one_le_h hm) le_rfl
  constructor
  · rw [X_eq ht.1.ne']
    exact mul_nonneg (correction_nonneg hm)
      (mul_nonneg ht.1.le (cot_nonneg ⟨ht.1, ht.2.le⟩))
  · refine (mul_le_mul_of_nonneg_left (X_upper ht) (correction_nonneg hm)).trans ?_
    unfold correction
    rcases final_cases hm with h | h
    · rw [h, sub_self, zero_div, zero_mul]
      exact mul_nonneg (by positivity) L_pos.le
    · rw [h, b_eq m]
      exact le_of_eq (by ring)

def sumX (m : ℕ) := ∑ s ∈ Finset.Icc 1 (h m), X (b m * s)

theorem sumX_bounds (hm : 64 ≤ m) :
    -(b m ^ 2 / 8) * L ≤ b m * sumX m + b m / 2 - L * log 2 ∧
    b m * sumX m + b m / 2 - L * log 2 ≤ b m ^ 2 / 8 * L := by
  have h0 : Control X (fun _ => 0) slopeLoss (b m * (0 : ℕ)) L := by
    simpa using X_control
  have he := h0.end_bounds (b_pos hm).le (Nat.zero_le (h m))
    (last_lt hm).le (last_le hm) X_L
  have hs : (∑ k ∈ Finset.Icc 0 (h m), X (b m * k)) = 1 + sumX m := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le (h m)), Finset.sum_insert]
    · simp [sumX, X_zero]
    · simp
  rw [Between, hs, Nat.cast_zero, mul_zero, integral_X, X_zero,
    slopeLoss_zero, slopeLoss_L] at he
  have h₁ := (X_correction hm).1
  have h₂ := (X_correction hm).2
  unfold correction at h₁ h₂
  constructor <;> linarith only [he.1, he.2, h₁, h₂]

theorem D_eq (hm : 64 ≤ m) : D m / scale m = -(sumX m / m) := by
  have hs : sumX m = b m * ∑ s ∈ Finset.Icc 1 (h m), (s : ℝ) * cot (b m * s) := by
    rw [sumX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_Icc.mp hi
    rw [X_eq (site_mem hm h.1 h.2).1.ne', mul_assoc]
  rw [D, scale, hs]
  have ha := (a_pos hm).ne'
  have ht := (tan_pos hm).ne'
  have hm' := (m_pos hm).ne'
  generalize (∑ s ∈ Finset.Icc 1 (h m), (s : ℝ) * cot (b m * s)) = S
  rw [b_eq m]
  field_simp

/-- Estimate (C) for the coefficient of the homogeneous solution. -/
theorem D_bounds (hm : 64 ≤ m) :
    1 / ((2*m : ℕ) : ℝ) - b m ^ 2 / 16 ≤ D m / scale m + 1/2 * log 2 ∧
    D m / scale m + 1/2 * log 2 ≤ 1 / ((2*m : ℕ) : ℝ) + b m ^ 2 / 16 := by
  have he : π * (D m / scale m + 1/2 * log 2 - 1 / ((2*m : ℕ) : ℝ)) =
      -(b m * sumX m + b m / 2 - L * log 2) := by
    rw [D_eq hm]
    unfold b L
    push_cast
    have hne := (m_pos hm).ne'
    field_simp
    ring
  have h₁ := (sumX_bounds hm).1
  have h₂ := (sumX_bounds hm).2
  unfold L at he h₁ h₂
  constructor <;> apply (mul_le_mul_iff_right₀ pi_pos).mp <;> linarith only [he,h₁,h₂]

end Erdos1045.Box.Green.Trap
