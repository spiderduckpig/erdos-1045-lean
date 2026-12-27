module

public import Diameter.FrozenFrame
public import Diameter.FourierAngle

/-!
# Norm and bilinear estimates on finite chord families
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Frozen (sizeSq)
open Real Finset

variable {ι : Type*} [Fintype ι] {X Y Z : ι → ℂ} {a b U V : ℝ}

theorem sum_pair_norm (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : sizeSq X ≤ U^2) (hY : sizeSq Y ≤ V^2) :
    ∑ i, ‖X i‖ * ‖Y i‖ ≤ U * V := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ ‖X i‖) (fun i ↦ ‖Y i‖)).trans ?_
  exact mul_le_mul ((Real.sqrt_le_iff).mpr ⟨hU,hX⟩) ((Real.sqrt_le_iff).mpr ⟨hV,hY⟩)
    (sqrt_nonneg _) hU

theorem bilinear_bound (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : sizeSq X ≤ U^2) (hY : sizeSq Y ≤ V^2) :
    |∑ i, (X i * Y i).re| ≤ U * V := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_pair_norm hU hV hX hY))
  refine sum_le_sum fun i _ ↦ ?_
  rw [← norm_mul]
  exact Complex.abs_re_le_norm _

theorem sizeSq_two (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : sizeSq X ≤ U^2) (hY : sizeSq Y ≤ V^2)
    (hZ : ∀ i, ‖Z i‖ ≤ a * ‖X i‖ + b * ‖Y i‖) :
    sizeSq Z ≤ (a*U + b*V)^2 := by
  have hxy := sum_pair_norm hU hV hX hY
  calc
    sizeSq Z ≤ ∑ i, (a^2 * ‖X i‖^2 + (2*a*b) * (‖X i‖ * ‖Y i‖) + b^2 * ‖Y i‖^2) := by
      refine sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (hZ i) 2).trans_eq ?_
      ring
    _ ≤ (a*U + b*V)^2 := by
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold sizeSq at hX hY
      rw [add_sq, mul_pow, mul_pow, show 2 * (a*U) * (b*V) = 2*a*b * (U*V) by ring]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hX (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hxy (by positivity)))
        (mul_le_mul_of_nonneg_left hY (sq_nonneg _))

theorem sizeSq_sum (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : sizeSq X ≤ U^2) (hY : sizeSq Y ≤ V^2) :
    sizeSq (X + Y) ≤ (U + V)^2 := by
  simpa only [one_mul] using sizeSq_two (Z := X+Y) (a := 1) (b := 1)
    zero_le_one zero_le_one hU hV hX hY (fun i ↦ by
      simp only [one_mul, Pi.add_apply]
      exact norm_add_le _ _)

theorem difference_squares (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : sizeSq (X - Y) ≤ U^2) (hY : sizeSq (X + Y) ≤ V^2) :
    |(∑ i, (X i ^ 2).re) - ∑ i, (Y i ^ 2).re| ≤ U*V := by
  rw [mul_comm U V]
  have hh := bilinear_bound hV hU hY hX
  simp only [Pi.add_apply, Pi.sub_apply, ← sq_sub_sq, Complex.sub_re, sum_sub_distrib] at hh
  exact hh

end Erdos1045.Spectral
