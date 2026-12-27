module

public import Diameter.Defs
public import Diameter.IntervalPairRound

@[expose] public section

namespace Erdos1045.SecantMatrix.LogPair

open Secant.Price

variable {d : Tick} {l k : ℤ} {z : ℂ}

theorem Safe.separated (h : Safe d l k) : 41/1000 ≤ ‖center d‖ := by
  have hs : (168100000000000000000000000000000000 : ℝ) ≤
      (d.x : ℝ) * d.x + (d.y : ℝ) * d.y := by exact_mod_cast h.1
  have hn := Complex.sq_norm (center d)
  simp only [Complex.normSq_apply, center] at hn
  have hp := norm_nonneg (center d)
  unfold center at hp ⊢
  nlinarith only [hs, hn, hp]

theorem inv_le {w : ℂ} (h : 1/25 ≤ ‖w‖) : ‖w⁻¹‖ ≤ 25 := by
  rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖w‖)]
  linarith only [h]

theorem inverse_bounds (hz : d.Near (10000000000000000000 * z) 2) (h : Safe d l k) :
    ‖z⁻¹‖ ≤ 25 ∧ ‖(center d)⁻¹‖ ≤ 25 ∧
      ‖z⁻¹ - (center d)⁻¹‖ ≤ 1/5000000000000000 := by
  have h₁ := center_bound hz
  have h₂ := h.separated
  have hw : 1/25 ≤ ‖center d‖ := by linarith only [h₂]
  have hr : 1/25 ≤ ‖z‖ := by linarith only [h₁, h₂, norm_sub_norm_le (center d) z]
  refine ⟨inv_le hr, inv_le hw, ?_⟩
  rw [inv_sub_inv' (norm_pos_iff.mp (by linarith only [hr] : 0 < ‖z‖))
    (norm_pos_iff.mp (by linarith only [hw] : 0 < ‖center d‖)), norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul (inv_le hr) h₁ (norm_nonneg _) (by norm_num))
    (inv_le hw) (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Erdos1045.SecantMatrix.LogPair
