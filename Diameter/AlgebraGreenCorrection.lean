module

public import Diameter.AlgebraGreenShape
public import Diameter.BoxTransfer
public import Diameter.Word
import Diameter.BuildAfterFourUnique

/-!
# Corrections on the near and far arcs

All the discrete comparisons here use the pointwise error bound.
The factor multiplying the cosine in the upper error is at most
0.00813 on the entire far arc.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Endpoint

open Real

variable {m j : ℕ} {t : ℝ}

theorem mesh_pos (hm : 64 ≤ m) : 0 < b m := by
  have hm' : 0 < m := by omega
  unfold b
  positivity

theorem mesh_le (hm : 64 ≤ m) : b m ≤ 0.0491 := by
  have h : (64 : ℝ) ≤ m := by exact_mod_cast hm
  rw [b, div_le_iff₀ (by linarith : (0:ℝ) < m)]
  linarith [pi_lt_d4]

theorem shift_le (hm : 64 ≤ m) : 1 / ((2*m:ℕ):ℝ) ≤ 1/128 := by
  have h : (128 : ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (by omega : 128 ≤ 2*m)
  exact one_div_le_one_div_of_le (by norm_num) h

theorem scale_lower (hm : 64 ≤ m) : 1 ≤ scale m := by
  have h : (128 : ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (by omega : 128 ≤ 2*m)
  have hz : 0 < ((2*m:ℕ):ℝ) := by linarith
  have ha : 0 < a m := div_pos pi_pos hz
  have hu : a m < π/2 := by
    rw [a, div_lt_iff₀ hz]
    nlinarith [pi_pos]
  exact (one_le_div ha).mpr (le_tan ha.le hu)

theorem scaled_upper (hm : 64 ≤ m) {c : ℝ} (hc : c ≤ 0)
    (he : err m j + K (b m * j) < c) : kernel (2*m) (j : ℤ) < c := by
  have hs := scale_lower hm
  rw [err, sub_add_cancel] at he
  have hp := (div_lt_iff₀ (show 0 < scale m by linarith)).mp he
  exact hp.trans_le (by nlinarith)

theorem grid (hm : 64 ≤ m) (j k r p q : ℕ)
    (hlo : k*m ≤ r*j + p) (hhi : r*j ≤ k*m + q) :
    (k:ℝ)*π - p*b m ≤ r*(b m * j) ∧ r*(b m * j) ≤ (k:ℝ)*π + q*b m := by
  have hz : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h : b m * m = π := div_mul_cancel₀ _ hz.ne'
  have h₁ : (k:ℝ)*m ≤ (r:ℝ)*j + p := by exact_mod_cast hlo
  have h₂ : (r:ℝ)*j ≤ (k:ℝ)*m + q := by exact_mod_cast hhi
  have ha := mul_le_mul_of_nonneg_left h₁ (mesh_pos hm).le
  have hb := mul_le_mul_of_nonneg_left h₂ (mesh_pos hm).le
  rw [← h]
  constructor <;> linarith

theorem cot_near (hl : 0.21 ≤ t) (hu : t ≤ π/12) : cot t ^ 2 ≤ 25 := by
  have ht : 0 < t := by linarith
  have hu' : t < π/2 := by linarith [pi_pos]
  have h₁ : 0.21 ≤ tan t := hl.trans (le_tan ht.le hu')
  have ht' : 0 < tan t := by linarith
  have h₂ : (tan t)⁻¹ ≤ 5 := by
    rw [inv_le_iff_one_le_mul₀ ht']
    linarith
  rw [cot_eq_cos_div_sin, ← inv_div, ← tan_eq_sin_div_cos]
  nlinarith [inv_pos.mpr ht']

theorem near_err (hm : 64 ≤ m) (he : Bounds m) (hj : 1 ≤ j) (hj' : j ≤ h m)
    (hl : 0.21 ≤ b m * j) (hu : b m * j ≤ π/12) : 0 ≤ err m j := by
  let d := 1 / ((2*m:ℕ):ℝ)
  have hz : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd : 0 < d := by unfold d; positivity
  have hb := mesh_pos hm
  have hbd : b m ≤ 8*d := by
    have heq : b m = 2*π*d := by
      unfold d b
      push_cast
      field_simp
    rw [heq]
    nlinarith [pi_lt_four]
  have hb2 : b m ^ 2 ≤ 0.4*d := by
    have hh := mul_le_mul hbd (show b m ≤ 0.05 by linarith [mesh_le hm])
      hb.le (by positivity)
    nlinarith
  have hc : 3 + 28*cot (b m * j) ^ 2 / 27 ≤ 30 := by linarith [cot_near hl hu]
  apply le_trans _ (he j hj hj').1
  refine mul_nonneg ?_ (green_cos_nonneg (by linarith) (by linarith [pi_pos]))
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ b m ^ 2 / 16 by positivity)
  change 0 ≤ d - _
  linarith

theorem cot_far (hl : π/4 ≤ t) (hu : t ≤ π/2) : cot t ^ 2 ≤ 1 := by
  have ht : 0 < t := by linarith [pi_pos]
  have hs := green_sin_pos ht hu
  have hc := green_cos_nonneg ht hu
  have hh := (div_le_one hs).mpr (far_cos_le_sin hl hu)
  rw [cot_eq_cos_div_sin]
  nlinarith [div_nonneg hc hs.le]

theorem far_err (hm : 64 ≤ m) (he : Bounds m) (hj : 1 ≤ j) (hj' : j ≤ h m)
    (hl : π/4 ≤ b m * j) (hu : b m * j ≤ π/2) :
    err m j ≤ 0.00813 * cos (b m * j) := by
  apply (he j hj hj').2.trans
  refine mul_le_mul_of_nonneg_right ?_ (green_cos_nonneg (by linarith [pi_pos]) hu)
  have h₁ : b m ^ 2 ≤ 0.002411 := by nlinarith [mesh_pos hm, mesh_le hm]
  have h₂ := mul_le_mul_of_nonneg_left (cot_far hl hu)
    (show 0 ≤ b m ^ 2 / 432 by positivity)
  linarith [shift_le hm]

end Erdos1045.Box.Green.Endpoint
