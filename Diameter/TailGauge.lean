module

public import Diameter.Defs
public import Diameter.TailRotation
import Diameter.BuildGroup0312

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v : ZMod n → ℂ}

theorem mean_square_bound (f : Fin n → ℝ) :
    mean f ^ 2 ≤ mean (fun i => f i ^ 2) := by
  have h := mean_le (f := fun _ : Fin n => 0)
    (g := fun i => f i ^ 2 - 2 * mean f * f i + mean f ^ 2)
    (fun i => by linarith only [sq_nonneg (f i - mean f)])
  rw [mean_const, mean_add, mean_sub, mean_mul, mean_const] at h
  linarith only [h]

theorem angular_cost (hn : 128 ≤ n) (θ : Fin n → ℝ)
    (hθ : (n : ℝ)^2 * mean (fun i => θ i ^ 2) ≤ 1.018 * energy (realList (grid θ)))
    (hS : √(energy (realList (grid θ))) < 7 / n) :
    |Real.sin (mean θ)| ≤ 0.1 / n := by
  have h₁ : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by positivity
  have h₂ : √(energy (realList (grid θ))) < 0.06 := by
    refine hS.trans_le ?_
    rw [div_le_iff₀ h₀]
    linarith only [h₁]
  have h₃ := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 0.06)).mp h₂
  refine Real.abs_sin_le_abs.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, div_pow, le_div_iff₀ (by positivity : 0 < (n : ℝ)^2)]
  linarith only [mul_le_mul_of_nonneg_left (mean_square_bound θ) (sq_nonneg (n : ℝ)),
    hθ, h₃]

theorem q_small (hm : n = 2*m) (hn : 128 ≤ n)
    (hq : ∀ i, |radial C i| ≤ 1.79) :
    Box.V (radial C) ≤ 1 ∧ √2 * ‖first (radial C)‖ ≤ 1.79 := by
  have he : Even n := ⟨m, by omega⟩
  have h : mean (fun i => radial C i ^ 2) ≤ 1.79 ^ 2 := by
    refine le_trans (mean_le (g := fun _ => 1.79 ^ 2) ?_) (mean_const _).le
    intro i
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq i) 2
  constructor
  · linarith only [V_bound he hn (radial C), h]
  · apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 1.79)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [V_harmonic he hn (radial C), Box.V_nonneg (radial C), h]

theorem gauge_radial (hm : n = 2*m) (hn : 128 ≤ n) (θ : Fin n → ℝ) (hs : Split C X v m)
    (hrot : |Real.sin (mean θ)| ≤ 0.1 / n)
    (hW : √(V (edgeReal v)) < 4 / n) (hq : ∀ i, |radial C i| ≤ 1.79) (i : Fin n) :
    |radial (rotated θ C) i| ≤ 1.8 := by
  have h₀ : 0 < (n : ℝ) := by positivity
  rw [lt_div_iff₀ h₀] at hW
  have hp : |transverse C i| ≤ 6 := by
    have h := hs.transverse_sup hm hn (show 0 ≤ √2 * ‖first (radial C)‖ by positivity)
      (first_square_of_sqrt rfl) (Real.sqrt_nonneg _) (Real.sq_sqrt (V_nonneg _)) i
    linarith only [h, (q_small hm hn hq).2, hW]
  have h₁ : |Real.sin (mean θ)| ≤ 0.001 := by
    refine hrot.trans ?_
    have ht : 128 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ h₀]
    linarith only [ht]
  rw [rotated_radial]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hr := mul_le_mul (Real.abs_cos_le_one (mean θ)) (hq i) (abs_nonneg _) zero_le_one
  have ht := mul_le_mul h₁ hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 0.001)
  linarith only [hr, ht]

theorem gauge_free (hm : n = 2*m) (hn : 128 ≤ n) (θ : Fin n → ℝ) (hs : Split C X v m)
    (hrot : |Real.sin (mean θ)| ≤ 0.1 / n)
    (hW : √(V (edgeReal v)) < 4 / n) (hq : ∀ i, |radial C i| ≤ 1.79) :
    √(V (edgeReal (rotated θ C))) < 5 / n := by
  have h₀ : 0 < (n : ℝ) := by positivity
  have hv := (q_small hm hn hq).1
  rw [radial_value hm hs.period] at hv
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hrot 2
  rw [sq_abs, div_pow] at h₁
  have h₂ := (Real.sqrt_lt' (by positivity : (0 : ℝ) < 4 / n)).mp hW
  rw [div_pow] at h₂
  rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < 5 / n), div_pow]
  have h₃ := mul_le_mul_of_nonneg_left hv (sq_nonneg (Real.sin (mean θ)))
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [rotated_energy θ hs, h₁, h₂, h₃,
    show 0 < ((n : ℝ)^2)⁻¹ by positivity]

theorem gauge (hm : n = 2*m) (hn : 128 ≤ n) (θ : Fin n → ℝ) (hs : Split C X v m)
    (hθ : (n : ℝ)^2 * mean (fun i => θ i ^ 2) ≤ 1.018 * energy (realList (grid θ)))
    (hS : √(energy (realList (grid θ))) < 7 / n)
    (hW : √(V (edgeReal v)) < 4 / n) (hq : ∀ i, |radial C i| ≤ 1.79) :
    ∃ X' v', Split (rotated θ C) X' v' m ∧ mean (rephase θ) = 0 ∧
      √(energy (realList (grid (rephase θ)))) < 8 / n ∧
      √(V (edgeReal v')) < 5 / n ∧ ∀ i, |radial (rotated θ C) i| ≤ 1.8 := by
  obtain ⟨X', v', ht⟩ := exists_split hm (by omega) (rotated_period θ hs.period)
  have hrot := angular_cost hn θ hθ hS
  refine ⟨X', v', ht, mean_rephase θ, ?_, ?_, gauge_radial hm hn θ hs hrot hW hq⟩
  · rw [rephase_energy]
    exact hS.trans (div_lt_div_of_pos_right (by norm_num) (by positivity))
  · rw [← ht.V_total]
    exact gauge_free hm hn θ hs hrot hW hq

end Erdos1045.Tail
