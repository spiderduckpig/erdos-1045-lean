module

public import Diameter.AlgebraGreenCorrection

/-!
# Grid endpoint tests for the Green kernel

The final four inequalities use the interior error bounds only.
The far arc estimate also holds at every intermediate grid site.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real
open Endpoint (grid mesh_le scale_lower scaled_upper near_err far_err)

variable {m j : ℕ}

theorem near_bound (hm : 64 ≤ m) (he : Bounds m) :
    0 ≤ kernel (2*m) (((m-1)/12 : ℕ) : ℤ) := by
  let j := (m-1)/12
  have hj : 1 ≤ j := by unfold j; omega
  have hj' : j ≤ h m := by unfold j h; omega
  have hi := grid hm j 1 12 12 0 (by unfold j; omega) (by unfold j; omega)
  norm_num at hi
  have hl : 0.21 ≤ b m * j := by linarith [pi_gt_d4, mesh_le hm]
  have hu : b m * j ≤ π/12 := by linarith
  have herr := near_err hm he hj hj' hl hu
  have hk := K_near_antitone ⟨by linarith, hu⟩ ⟨by linarith [pi_pos], le_rfl⟩ hu
  have hs : 0 < scale m := by linarith [scale_lower hm]
  rw [err] at herr
  have hq : 0 ≤ kernel (2*m) (j : ℤ) / scale m := by linarith [K_pi_div_twelve]
  simpa only [zero_mul] using (le_div_iff₀ hs).mp hq

theorem compare_far (hm : 64 ≤ m) (he : Bounds m) (hj : 1 ≤ j) (hj' : j ≤ h m)
    {u c θ : ℝ} (hl : π/4 ≤ b m * j) (hu : b m * j ≤ θ) (ht : θ ≤ π/2)
    (hc : cos (b m * j) ≤ c) (hk : K θ < u) (hs : u + 0.00813*c ≤ 0) :
    kernel (2*m) (j : ℤ) < u + 0.00813*c := by
  have herr := far_err hm he hj hj' hl (hu.trans ht)
  have hmono := K_far_monotone ⟨hl, hu.trans ht⟩ ⟨hl.trans hu, ht⟩ hu
  apply scaled_upper hm hs
  linarith

theorem first_strict (hm : 64 ≤ m) (he : Bounds m) :
    kernel (2*m) ((m/4+1 : ℕ) : ℤ) < -0.18 := by
  let j := m/4 + 1
  have hj : 1 ≤ j := by unfold j; omega
  have hj' : j ≤ h m := by unfold j h; omega
  have hi := grid hm j 1 4 0 4 (by unfold j; omega) (by unfold j; omega)
  norm_num at hi
  have hl : π/4 ≤ b m * j := by linarith
  have hu : b m * j ≤ 0.835 := by linarith [pi_lt_d4, mesh_le hm]
  exact (compare_far hm he hj hj' hl hu (by linarith [pi_gt_three])
    (cos_le_one _) K_835 (by norm_num)).trans (by norm_num)

theorem first_bound (hm : 64 ≤ m) (he : Bounds m) :
    kernel (2*m) ((m/4+1 : ℕ) : ℤ) ≤ -0.17 :=
  (first_strict hm he).le.trans (by norm_num)

theorem far_bound (hm : 64 ≤ m) (he : Bounds m) (hf : Far m j) :
    kernel (2*m) (j : ℤ) < -0.083 := by
  unfold Far at hf
  have hj : 1 ≤ j := by omega
  have hj' : j ≤ h m := by unfold h; omega
  have h₁ := (grid hm j 1 4 0 (4*j) (by omega) (by omega)).1
  have h₂ := (grid hm j 5 12 (5*m) 0 (by omega) (by omega)).2
  norm_num at h₁ h₂
  have hl : π/4 ≤ b m * j := by linarith
  have hu : b m * j ≤ 5*π/12 := by linarith
  rcases le_total (b m * j) (π/3) with ht | ht
  · exact (compare_far hm he hj hj' hl ht (by linarith [pi_pos])
      (cos_le_one _) K_pi_div_three (by norm_num)).trans (by norm_num)
  have hc : cos (b m * j) ≤ 1/2 := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) ht
  exact (compare_far hm he hj hj' hl hu (by linarith [pi_pos])
    hc K_five_pi_div_twelve (by norm_num)).trans (by norm_num)

theorem last_bound (hm : 64 ≤ m) (he : Bounds m) :
    kernel (2*m) (((5*m-1)/12 : ℕ) : ℤ) < -0.083 :=
  far_bound hm he (by unfold Far; omega)

theorem width_bound (hm : 64 ≤ m) (he : Bounds m) :
    kernel (2*m) (Word.width m : ℤ) < -0.15247 := by
  let j := Word.width m
  have hj : 1 ≤ j := by unfold j Word.width; omega
  have hj' : j ≤ h m := by unfold j Word.width h; omega
  have hi := grid hm j 1 3 1 1 (by unfold j Word.width; omega) (by unfold j Word.width; omega)
  norm_num at hi
  have hl' : 1.03 ≤ b m * j := by linarith [pi_gt_d4, mesh_le hm]
  have hl : π/4 ≤ b m * j := by linarith [pi_lt_four]
  have hu : b m * j ≤ 1.064 := by linarith [pi_lt_d4, mesh_le hm]
  have hc := (cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1.03)
    (by linarith [pi_gt_three] : b m * j ≤ π) hl').trans cos_103.le
  exact (compare_far hm he hj hj' hl hu (by linarith [pi_gt_three])
    hc K_1064 (by norm_num)).trans (by norm_num)

theorem price_bound (hm : 64 ≤ m) (he : Bounds m) :
    12 < price m (Word.width m) := by
  have ha := amplitude_lb (n := 2*m) (by omega)
  have hb : (1.57 : ℝ)^2 < amplitude (2*m)^2 := by nlinarith
  have hp : 0 < amplitude (2*m)^2 := by nlinarith
  unfold price
  nlinarith [mul_lt_mul_of_pos_left (width_bound hm he) hp]

end Erdos1045.Box.Green
