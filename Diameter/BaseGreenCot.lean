module

public import Diameter.BoxGreen
public import Diameter.BaseTrapGrid
public import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Diameter.BuildAfterProjectionCross

/-!
# The removable endpoint in the normalization sum

Use cos x / sinc x at zero. The derivative on the open interval is the
negative of an increasing function with endpoint values 0 and π/2.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Trap

open Set Real Filter Trapezoid
open MeasureTheory (volume)

abbrev L : ℝ := π / 2

variable {x y : ℝ}

theorem L_pos : 0 < L := pi_div_two_pos

theorem sin_pos (hx : x ∈ Ioc 0 L) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (by unfold L; linarith [pi_pos]))

theorem cos_nonneg (hx : x ∈ Icc 0 L) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr L_pos.le).trans hx.1, hx.2⟩

theorem cos_pos (hx : x ∈ Ioo 0 L) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨(neg_nonpos.mpr L_pos.le).trans_lt hx.1, hx.2⟩

theorem cot_nonneg (hx : x ∈ Ioc 0 L) : 0 ≤ cot x := by
  rw [cot_eq_cos_div_sin]
  exact div_nonneg (cos_nonneg ⟨hx.1.le, hx.2⟩) (sin_pos hx).le

theorem sin_mul_cot (hx : x ∈ Ioc 0 L) : sin x * cot x = cos x := by
  rw [cot_eq_cos_div_sin, mul_div_cancel₀ _ (sin_pos hx).ne']

theorem cot_L : cot L = 0 := by simp [L, cot_eq_cos_div_sin]

theorem xcot_le_one (hx : x ∈ Ioc 0 L) : x * cot x ≤ 1 := by
  rcases hx.2.eq_or_lt with h | h
  · rw [h, cot_L, mul_zero]
    exact zero_le_one
  have ht := le_tan hx.1.le h
  rw [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos ⟨hx.1, h⟩)] at ht
  rw [cot_eq_cos_div_sin, ← mul_div_assoc, div_le_one (sin_pos hx)]
  exact ht

theorem cot_deriv (hx : x ∈ Ioc 0 L) :
    HasDerivAt cot (-(1 / sin x ^ 2)) x := by
  have he : cot = cos / sin := funext cot_eq_cos_div_sin
  rw [he]
  convert (hasDerivAt_cos x).div (hasDerivAt_sin x) (sin_pos hx).ne' using 1
  rw [← neg_div]
  exact congrArg (· / sin x ^ 2) (by nlinarith [sin_sq_add_cos_sq x])

theorem cot_anti : AntitoneOn cot (Ioc 0 L) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (f' := fun x => -(1 / sin x ^ 2))
  · exact continuousOn_of_forall_continuousAt fun _ hx => (cot_deriv hx).continuousAt
  · exact fun _ hx => (cot_deriv (interior_subset hx)).hasDerivWithinAt
  · exact fun _ _ => neg_nonpos.mpr (by positivity)

/-- Continuous extension of x cot x. -/
def X (x : ℝ) : ℝ := cos x / sinc x

theorem X_zero : X 0 = 1 := by simp [X]
theorem X_L : X L = 0 := by simp [X, L]

theorem X_eq (hx : x ≠ 0) : X x = x * cot x := by
  rw [X, sinc_of_ne_zero hx, cot_eq_cos_div_sin, div_div_eq_mul_div]
  ring

theorem sinc_ne (hx : x ∈ Icc 0 L) : sinc x ≠ 0 := by
  rcases hx.1.eq_or_lt with h | h
  · simp [← h]
  rw [sinc_of_ne_zero h.ne']
  exact div_ne_zero (sin_pos ⟨h,hx.2⟩).ne' h.ne'

theorem X_cont : ContinuousOn X (Icc 0 L) :=
  continuous_cos.continuousOn.div continuous_sinc.continuousOn fun _ hx => sinc_ne hx

/-- Minus the derivative of X with its value at zero supplied by real division. -/
def slopeLoss (x : ℝ) : ℝ := x / sin x ^ 2 - cot x

theorem slopeLoss_zero : slopeLoss 0 = 0 := by simp [slopeLoss, cot_eq_cos_div_sin]
theorem slopeLoss_L : slopeLoss L = L := by rw [slopeLoss, cot_L]; simp [L]

theorem slopeLoss_nonneg (hx : x ∈ Ioc 0 L) : 0 ≤ slopeLoss x := by
  have hs := sin_pos hx
  rw [slopeLoss, sub_nonneg, cot_eq_cos_div_sin]
  field_simp
  nlinarith [sin_le hx.1.le, mul_le_mul_of_nonneg_right (cos_le_one x) hs.le]

theorem slopeLoss_deriv (hx : x ∈ Ioc 0 L) :
    HasDerivAt slopeLoss (2 * (1 - x * cot x) / sin x ^ 2) x := by
  have hs := (sin_pos hx).ne'
  convert ((hasDerivAt_id' x).div ((hasDerivAt_sin x).pow 2) (pow_ne_zero 2 hs)).sub
    (cot_deriv hx) using 1
  · rfl
  simp only [Pi.pow_apply, cot_eq_cos_div_sin, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem slopeLoss_mono : MonotoneOn slopeLoss (Icc 0 L) := by
  have h : MonotoneOn slopeLoss (Ioc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (f' := fun x => 2 * (1 - x * cot x) / sin x ^ 2)
    · exact continuousOn_of_forall_continuousAt fun _ hx => (slopeLoss_deriv hx).continuousAt
    · exact fun _ hx => (slopeLoss_deriv (interior_subset hx)).hasDerivWithinAt
    · exact fun _ hx => div_nonneg (mul_nonneg zero_le_two
        (sub_nonneg.mpr (xcot_le_one (interior_subset hx)))) (sq_nonneg _)
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, slopeLoss_zero]
    rcases hy.1.eq_or_lt with h1 | h1
    · rw [← h1, slopeLoss_zero]
    exact slopeLoss_nonneg ⟨h1, hy.2⟩
  exact h ⟨h0, hx.2⟩ ⟨h0.trans_le hxy, hy.2⟩ hxy

theorem X_control : Control X (fun _ => 0) slopeLoss 0 L := by
  refine ⟨X_cont, fun _ _ _ _ _ => le_rfl, slopeLoss_mono, ?_⟩
  intro x hx
  have hd := (hasDerivAt_id' x).mul (cot_deriv ⟨hx.1,hx.2.le⟩)
  have he : 0 - slopeLoss x = 1 * cot x + x * -(1 / sin x ^ 2) := by
    unfold slopeLoss
    ring
  rw [he]
  exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hx.1.ne').mono fun _ hy => X_eq hy)

/-- Writing x log(sin x) as (sin x log(sin x))/sinc x handles the endpoint. -/
theorem xlogsin_cont : ContinuousOn (fun x => x * log (sin x)) (Icc 0 L) := by
  have hc := (continuous_mul_log.comp continuous_sin).continuousOn.div
    continuous_sinc.continuousOn (fun x hx => sinc_ne hx)
  refine hc.congr fun x hx => ?_
  change x * log (sin x) = sin x * log (sin x) / sinc x
  rcases hx.1.eq_or_lt with h | h
  · simp [← h]
  have hs := (sin_pos ⟨h,hx.2⟩).ne'
  rw [sinc_of_ne_zero h.ne']
  field_simp

theorem integral_X : (∫ x in 0..L, X x) = L * log 2 := by
  have hi : IntervalIntegrable (fun x => log (sin x)) volume 0 L := intervalIntegrable_log_sin
  have hj := X_control.integrable L_pos.le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le L_pos.le xlogsin_cont
    (f' := fun x => log (sin x) + X x)
    (fun x hx => by
      rw [X_eq hx.1.ne', cot_eq_cos_div_sin, ← one_mul (log (sin x))]
      exact (hasDerivAt_id' x).mul ((hasDerivAt_sin x).log (sin_pos ⟨hx.1,hx.2.le⟩).ne'))
    (hi.add hj)
  rw [intervalIntegral.integral_add hi hj, integral_log_sin_zero_pi_div_two] at he
  simp only [L, sin_pi_div_two, log_one, mul_zero, zero_mul, sub_zero] at he
  unfold L
  linarith

end Erdos1045.Box.Green.Trap
