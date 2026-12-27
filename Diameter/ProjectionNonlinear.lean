module

public import Diameter.ProjectionPairLayers

/-!
# The nonlinear part of the missing-contact test

The bound holds for every sign assignment. In particular the angular
sum with inverse-square weights can be charged on all unordered pairs.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem cut_sine_bound (z : Fin n → ℂ) :
    ∑ i, ∑ j, (Projection.cotScale n i j * Projection.sine
      (Projection.ratio z (regular n) i j))^2 ≤ 2 * sineSum z := by
  rw [Projection.pair_layers
    (fun i j => (Projection.cotScale n i j *
      Projection.sine (Projection.ratio z (regular n) i j))^2)
    (fun i j => by rw [Projection.cotScale_symm, Projection.ratio_symm])
    (fun i => by simp [Projection.sine]), sineSum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) zero_le_two
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (weight_pos n k).le
  rw [Projection.ratio_layer z hk, mul_pow, Complex.sin_arg, Projection.sine]
  have hp : 0 ≤ Projection.cotScale n i (i+(k:Fin n)) := by
    unfold Projection.cotScale
    positivity
  have hs := pow_le_pow_left₀ hp (Projection.cotScale_layer hk i) 2
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_
  rw [div_pow, one_pow]
  ring

theorem cut_radius_bound (hr : RadiusBounds z) (i j : Fin n) :
    ‖Projection.ratio z (regular n) i j‖ + 1/‖Projection.ratio z (regular n) i j‖ + 2 ≤ 4.65 := by
  obtain ⟨hl,hu⟩ := Projection.ratio_of_layers (P := fun c => 0.47 ≤ ‖c‖ ∧ ‖c‖ ≤ 1.8)
    (by norm_num) hr i j
  have hp : 0 < ‖Projection.ratio z (regular n) i j‖ := by linarith
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le',div_le_iff₀ hp]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl]

theorem cut_angular_bound (hr : RadiusBounds z) :
    ∑ i, ∑ j, Projection.angular (Projection.ratio z (regular n) i j) ≤
      2 * (angularTotal z * 100 / 47) := by
  rw [Projection.ratio_layers z Projection.angular (by simp [Projection.angular]),angularTotal]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [show 2 * (∑ k ∈ layers n, weight n k * angular z k) * 100 / 47 =
    (200/47) * ∑ k ∈ layers n, weight n k * angular z k by ring, mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos n k).le
  rw [angular,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hl := (hr k hk i).1
  have he : 0 ≤ ‖ratio z k i‖ - (ratio z k i).re := sub_nonneg.mpr (Complex.re_le_norm _)
  rw [Projection.angular, show 1 - (ratio z k i).re / ‖ratio z k i‖ =
    (‖ratio z k i‖ - (ratio z k i).re) / ‖ratio z k i‖ by
      rw [sub_div,div_self (show ‖ratio z k i‖ ≠ 0 by linarith)]]
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < ‖ratio z k i‖)]
  linarith only [mul_le_mul_of_nonneg_left hl he]

theorem nonlinear_cut (hn : 128 ≤ n) (hi : Function.Injective z) (hr : RadiusBounds z)
    (η : Fin n → ℝ) :
    (2 * (∑ i, ∑ j, ‖Projection.error z (regular n) i j‖) +
      Projection.crossError z (regular n) η) / n ≤
      4 * (reciprocalSum z + angularTotal z * 100 / 47) / 128 +
      2 / Real.pi * Real.sqrt (4.65 * reciprocalSum z * sineSum z) := by
  have hR : 0 ≤ reciprocalSum z :=
    sum_nonneg fun k _ => mul_nonneg (weight_pos n k).le
      (sum_nonneg fun _ _ => Projection.radial_nonneg _)
  have hB : 0 ≤ sineSum z :=
    sum_nonneg fun k _ => mul_nonneg (weight_pos n k).le
      (sum_nonneg fun _ _ => by positivity)
  have hA : 0 ≤ angularTotal z :=
    mul_nonneg zero_le_two (sum_nonneg fun k _ =>
      mul_nonneg (weight_pos n k).le (angular_nonneg z _))
  have h₁ := Projection.crossError_le hi (regular_injective n) η (Projection.cotScale n)
    hR (by norm_num : (0:ℝ) ≤ 4.65) hB (Projection.radial_layers z).le
    (cut_radius_bound hr) (cut_sine_bound z) (fun i j _ => (Projection.cotScale_eq i j).le)
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₂ : 4 * (reciprocalSum z + angularTotal z * 100/47) / n ≤
      4 * (reciprocalSum z + angularTotal z * 100/47) / 128 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hn'
  simp only [Projection.error,
    Projection.residual_norm_eq (Projection.ratio_ne_zero hi (regular_injective n) _ _),
    sum_add_distrib,Projection.radial_layers]
  refine le_trans ?_ (add_le_add h₂ le_rfl)
  rw [div_le_iff₀ h₀, add_mul, div_mul_cancel₀ _ h₀.ne']
  linarith only [h₁,cut_angular_bound hr]

end Erdos1045.Cone
