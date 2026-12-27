module

public import Diameter.ConeLower
public import Diameter.ConeTables
import Diameter.BuildAfterFrozenState

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem angularTotal_nonneg (z : Fin n → ℂ) : 0 ≤ angularTotal z :=
  mul_nonneg zero_le_two (sum_nonneg fun k _ =>
    mul_nonneg (weight_pos n k).le (angular_nonneg z k))

theorem deviationSum_nonneg (z : Fin n → ℂ) : 0 ≤ deviationSum z :=
  sum_nonneg fun k _ => mul_nonneg (weight_pos n k).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem RadiusBounds.deviation (h : RadiusBounds z) : deviationSum z ≤ 3.1 * totalEntropy z := by
  rw [deviationSum, totalEntropy, Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_left_comm, entropy_eq z hk]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos n k).le
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact deviation_bound ((by norm_num : (0:ℝ) < 0.47).trans_le (h k hk i).1) (h k hk i).2

theorem reciprocal_bound {x : ℝ} (hx : 0.47 ≤ x) :
    (x-1)^2 / x ≤ 2.8 * phi x := by
  have h : 0 < x := by linarith
  rw [div_le_iff₀ h]
  linarith only [phi_lower h, mul_le_mul_of_nonneg_right hx (phi_nonneg h), phi_nonneg h]

theorem RadiusBounds.reciprocal (h : RadiusBounds z) :
    reciprocalSum z ≤ 2.8 * totalEntropy z := by
  rw [reciprocalSum, totalEntropy, Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_left_comm, entropy_eq z hk]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos n k).le
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => reciprocal_bound (h k hk i).1

theorem full_deviation (hr : RadiusBounds z) (hl : 3.1 * totalEntropy z + angularTotal z < 3.5) :
    ∑ k ∈ layers n, weight n k * (∑ i, ‖ratio z k i - 1‖^2) < 3.5 := by
  have he (k : ℕ) :
      weight n k * (∑ i, ‖ratio z k i - 1‖^2) =
      weight n k * (∑ i, (‖ratio z k i‖-1)^2) + 2 * (weight n k * angular z k) := by
    simp only [deviation_formula, sum_add_distrib, ← Finset.mul_sum, angular]
    ring
  simp only [he, sum_add_distrib, ← Finset.mul_sum]
  exact lt_of_le_of_lt (add_le_add hr.deviation (le_refl _)) hl

def maxEdge (z : Fin n → ℂ) : ℝ := 1 + V z 1 1 + √(2 * V z 1 1)

theorem edge_le (hn : 2 ≤ n) (hi : Function.Injective z) (i : Fin n) :
    ‖ratio z 1 i‖ ≤ maxEdge z := by
  have hp := edge_phi hn hi i
  have ht := Projection.le_one_add_phi_add_sqrt
    (ratio_pos (k := 1) hi (mem_layers.mpr ⟨by omega, by omega⟩) i)
  exact ht.trans (add_le_add (add_le_add le_rfl hp)
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp zero_le_two)))

theorem angle_small_of_loss {c : ℂ} (hc : 0.47 ≤ ‖c‖) (hl : ‖c‖ - c.re ≤ 0.016) :
    |c.arg| ≤ 0.27 := by
  have he : 0.035 ≤ 1 - cos 0.27 := by
    rw [show (0.27:ℝ) = 2 * 0.135 by norm_num, cos_two_mul_eq_one_sub]
    nlinarith only [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.135),
      sq_nonneg (sin 0.135 - 0.134)]
  by_contra! h
  have ht := cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (Complex.abs_arg_le_pi c) h
  rw [cos_abs] at ht
  have h₀ : 0 < ‖c‖ := by linarith
  have h₁ := mul_le_mul hc (show 0.035 ≤ 1 - cos c.arg by linarith) (by norm_num) h₀.le
  rw [mul_sub, mul_one, Complex.norm_mul_cos_arg] at h₁
  linarith only [h₁, hl]

def AngleBounds (z : Fin n → ℂ) : Prop :=
  ∀ k ∈ layers n, ∀ i, |(ratio z k i).arg| ≤ 0.27

theorem all_angles (hn : 128 ≤ n) (hc : SupportsCaps z) (hr : RadiusBounds z)
    (hH : edgeAngle z ≤ 1.985) (hu : V z 1 1 ≤ 0.20) : AngleBounds z := by
  intro k hk i
  have hk₀ := (mem_layers.mp hk).1
  by_cases he : k = 1
  · subst k
    refine angle_small_of_loss (hr 1 hk i).1 (le_trans ?_ (edge_loss hn hH))
    exact single_le_sum (f := fun j => ‖ratio z 1 j‖ - (ratio z 1 j).re)
      (fun _ _ => sub_nonneg.mpr (Complex.re_le_norm _)) (mem_univ i)
  exact (cut_angles hn hc (by linarith) hu hk (by omega) i).le

theorem angular_point {c : ℂ} (hr : ‖c‖ ≤ 1.8) (ha : |c.arg| ≤ 0.27) :
    ‖c‖ - c.re ≤ 0.072 := by
  have hh := height_bound ha (by norm_num)
  have ht := mul_le_mul_of_nonneg_left hh (norm_nonneg c)
  rw [mul_sub, mul_one, Complex.norm_mul_cos_arg] at ht
  unfold height at ht
  linarith only [ht, hr]

end Erdos1045.Cone
