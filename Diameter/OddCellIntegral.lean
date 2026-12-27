module

public import Diameter.Defs
public import Diameter.OddCellDefs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Diameter.BuildAfterMatrixRoot60

/-!
# Integrals against the absolute third harmonic

On a full turn this function has mass four. Translating through a
sixth of a turn leaves it fixed and cancels modes two and four.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Cell

open Real MeasureTheory intervalIntegral

theorem abs_cos_period (s : ℝ) :
    (∫ x in s..s + π, |cos x|) = 2 := by
  have hp : Function.Periodic (fun x ↦ |cos x|) π :=
    fun x ↦ by simp only [cos_add_pi, abs_neg]
  rw [hp.intervalIntegral_add_eq s (-(π/2)), show -(π/2) + π = π/2 by ring]
  calc
    (∫ x in -(π/2)..π/2, |cos x|) = ∫ x in -(π/2)..π/2, cos x := by
      refine integral_congr fun x hx ↦ abs_of_nonneg (cos_nonneg_of_mem_Icc ?_)
      rw [Set.uIcc_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2)] at hx
      simpa only [neg_div] using hx
    _ = 2 := by rw [integral_cos, sin_neg, sin_pi_div_two]; norm_num

theorem third_integral (s p : ℝ) :
    (∫ x in s..s + 2*π, |cos (3*x+p)|) = 4 := by
  have hp : Function.Periodic (fun x ↦ |cos x|) π :=
    fun x ↦ by simp only [cos_add_pi, abs_neg]
  have hh := hp.intervalIntegral_add_zsmul_eq 6 (3*s+p)
    (fun x y ↦ continuous_cos.abs.intervalIntegrable x y)
  rw [abs_cos_period] at hh
  rw [integral_comp_mul_add (fun x ↦ |cos x|) (by norm_num : (3 : ℝ) ≠ 0) p,
    show 3*(s + 2*π)+p = 3*s+p+(6:ℤ) • π by rw [zsmul_eq_mul]; push_cast; ring,
    hh, smul_eq_mul, zsmul_eq_mul]
  norm_num

private theorem integral_shift {g : ℝ → ℝ} (hp : Function.Periodic g (2*π)) (s d : ℝ) :
    (∫ x in s..s+2*π, g (x+d)) = ∫ x in s..s+2*π, g x := by
  rw [integral_comp_add_right, show s+2*π+d = s+d+2*π by ring,
    hp.intervalIntegral_add_eq (s+d) s]

private theorem integral_cancel {g : ℝ → ℝ} (hc : Continuous g)
    (hp : Function.Periodic g (2*π)) (s d : ℝ)
    (hh : ∀ x : ℝ, g (x+d) + g (x + -d) = -g x) :
    (∫ x in s..s+2*π, g x) = 0 := by
  have ht : (∫ x in s..s+2*π, g (x+d) + g (x + -d)) = ∫ x in s..s+2*π, -g x :=
    integral_congr fun x _ ↦ hh x
  have hcont (t : ℝ) : Continuous (fun x ↦ g (x+t)) := by fun_prop
  rw [intervalIntegral.integral_add
    ((hcont d).intervalIntegrable _ _) ((hcont (-d)).intervalIntegrable _ _),
    integral_shift hp, integral_shift hp, intervalIntegral.integral_neg] at ht
  linarith

private theorem cos_shift {k : ℕ} (hk : k = 2 ∨ k = 4) :
    cos ((k : ℝ) * (π/3)) = - (1/2) := by
  rcases hk with rfl | rfl
  · rw [Nat.cast_ofNat, show 2 * (π/3) = π - π/3 by ring, cos_pi_sub, cos_pi_div_three]
  · rw [Nat.cast_ofNat, show 4 * (π/3) = π/3 + π by ring, cos_add_pi, cos_pi_div_three]

theorem third_cross (s p q : ℝ) {k : ℕ} (hk : k = 2 ∨ k = 4) :
    (∫ x in s..s+2*π, |cos (3*x+p)| * cos ((k:ℝ)*x+q)) = 0 := by
  let g (x : ℝ) := |cos (3*x+p)| * cos ((k:ℝ)*x+q)
  have hp : Function.Periodic g (2*π) := by
    intro x
    unfold g
    rw [show 3*(x+2*π)+p = 3*x+p+((3:ℕ):ℝ)*(2*π) by push_cast; ring,
      show (k:ℝ)*(x+2*π)+q = k*x+q+k*(2*π) by ring,
      cos_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
  refine integral_cancel (g := g) (by unfold g; fun_prop) hp s (π/3) fun x ↦ ?_
  unfold g
  rw [show 3*(x+π/3)+p = 3*x+p+π by ring, show 3*(x + -(π/3))+p = 3*x+p-π by ring,
      cos_add_pi, cos_sub_pi, abs_neg,
      show (k:ℝ)*(x+π/3)+q = k*x+q+k*(π/3) by ring,
      show (k:ℝ)*(x + -(π/3))+q = k*x+q-k*(π/3) by ring,
      Real.cos_add (k*x+q), Real.cos_sub (k*x+q), cos_shift hk]
  ring

end Erdos1045.Box.Green.Cell
