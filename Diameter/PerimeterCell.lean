module

public import Diameter.PerimeterPrimitive
import Diameter.BuildGroup0331

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real Set MeasureTheory

variable {f f' f'' : ℝ → ℝ} {u t x y C l r d : ℝ}

theorem W_cont (u : ℝ) (hl : 0 < l) (hr : r ≤ π/2) :
    ContinuousOn (W u) (Icc l r) := by
  intro x hx
  have hp := (hasDerivAt_P (hl.trans_le hx.1) (hx.2.trans hr)).continuousAt.abs
  have hs : ContinuousAt (fun y => u * |sin (3*y)|) x := by fun_prop
  have hh : ContinuousAt (W u) x := hp.max hs
  exact hh.continuousWithinAt

theorem W_int (u : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ π/2) :
    IntervalIntegrable (W u) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlr]
  exact W_cont u hl hr

def tangent (v slope C t y : ℝ) : ℝ := v + slope * (y-t) - C*(y-t)^2/2

def tangentArea (v slope C t y : ℝ) : ℝ :=
  v * (y-t) + slope * (y-t)^2/2 - C*(y-t)^3/6

theorem tangent_integral (v slope C t l r : ℝ) :
    (∫ x in l..r, tangent v slope C t x) =
      tangentArea v slope C t r - tangentArea v slope C t l := by
  have hc : Continuous (tangent v slope C t) := by unfold tangent; fun_prop
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hc.intervalIntegrable l r)
  intro y _
  have hi := (hasDerivAt_id' y).sub_const t
  refine (((hi.const_mul v).add (((hi.pow 2).const_mul slope).div_const 2)).sub
    (((hi.pow 3).const_mul C).div_const 6)).congr_deriv ?_
  unfold tangent
  ring

theorem tangent_to_W (ht : t ∈ Icc l r) (hl : 0 < l) (hr : r ≤ π/2)
    (hs : f t = W u t) (hW : ∀ y, f y ≤ W u y)
    (hf : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (h₀ : ∀ x ∈ Icc l r, HasDerivAt f' (f'' x) x)
    (h₁ : ∀ x ∈ Icc l r, -C ≤ f'' x) :
    tangentArea (W u t) (f' t) C t r - tangentArea (W u t) (f' t) C t l ≤
      ∫ x in l..r, W u x := by
  have hc : Continuous (tangent (W u t) (f' t) C t) := by unfold tangent; fun_prop
  have hlr := ht.1.trans ht.2
  rw [← tangent_integral]
  apply intervalIntegral.integral_mono_on hlr (hc.intervalIntegrable l r) (W_int u hl hlr hr)
  intro y hy
  unfold tangent
  rw [← hs]
  exact (tangent_lower hf h₀ h₁ ht hy).trans (hW y)

theorem full_cell (hd : 0 < d) (ht : d ≤ t) (ht' : t + d/2 ≤ π/2)
    (hs : f t = W u t) (hW : ∀ y, f y ≤ W u y)
    (hf : ∀ x ∈ Icc (t-d/2) (t+d/2), HasDerivAt f (f' x) x)
    (h₀ : ∀ x ∈ Icc (t-d/2) (t+d/2), HasDerivAt f' (f'' x) x)
    (h₁ : ∀ x ∈ Icc (t-d/2) (t+d/2), -C ≤ f'' x) :
    d * W u t ≤ (∫ x in (t-d/2)..(t+d/2), W u x) + C*d^3/24 := by
  have hm : t ∈ Icc (t-d/2) (t+d/2) := ⟨by linarith, by linarith⟩
  have hi := tangent_to_W hm (by linarith) ht' hs hW hf h₀ h₁
  unfold tangentArea at hi
  linarith only [hi]

theorem negP_W (u y : ℝ) : -P y ≤ W u y :=
  (neg_le_abs _).trans (le_max_left _ _)

theorem sine_W {s : ℝ} (hs : |s| ≤ u) (y : ℝ) : s * sin (3*y) ≤ W u y := by
  refine le_trans (le_abs_self _) (le_trans ?_ (le_max_right _ _))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem negP_cell (hd : 0 < d) (ht : d ≤ t) (ht' : t + d/2 ≤ π/2)
    (hc : 9 ≤ C) (hs : -P t = W u t) :
    d * W u t ≤ (∫ x in (t-d/2)..(t+d/2), W u x) + C*d^3/24 := by
  refine full_cell (f := fun y => -P y) (f' := fun y => -P' y) (f'' := fun y => -P'' y)
    hd ht ht' hs (negP_W u) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_P (by linarith [hx.1]) (hx.2.trans ht')).neg
  · exact fun x hx => (hasDerivAt_P' (by linarith [hx.1]) (hx.2.trans ht')).neg
  · exact fun x hx => neg_le_neg ((P''_upper (by linarith [hx.1]) (hx.2.trans ht')).trans hc)

theorem sine_deriv (s x : ℝ) :
    HasDerivAt (fun y => s * sin (3*y)) (3*s*cos (3*x)) x := by
  refine (((hasDerivAt_id' x).const_mul 3).sin.const_mul s).congr_deriv ?_
  ring

theorem sine_deriv' (s x : ℝ) :
    HasDerivAt (fun y => 3*s*cos (3*y)) (-9*s*sin (3*x)) x := by
  refine (((hasDerivAt_id' x).const_mul 3).cos.const_mul (3*s)).congr_deriv ?_
  ring

theorem sine_lower {s : ℝ} (hs : |s| ≤ 1) (hc : 9 ≤ C) (x : ℝ) :
    -C ≤ -9*s*sin (3*x) := by
  have hm : |s * sin (3*x)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_sin_le_one _)
  linarith only [hc, (abs_le.mp hm).2]

theorem sine_cell (hd : 0 < d) (ht : d ≤ t) (ht' : t + d/2 ≤ π/2)
    (hc : 9 ≤ C) (hu : u ≤ 1) {s : ℝ} (hs : |s| ≤ u) (he : s * sin (3*t) = W u t) :
    d * W u t ≤ (∫ x in (t-d/2)..(t+d/2), W u x) + C*d^3/24 :=
  full_cell (f := fun y => s * sin (3*y)) (f' := fun y => 3*s*cos (3*y))
    (f'' := fun y => -9*s*sin (3*y)) hd ht ht' he (sine_W hs)
    (fun x _ => sine_deriv s x) (fun x _ => sine_deriv' s x)
    (fun x _ => sine_lower (hs.trans hu) hc x)

end Erdos1045.Box.Green.Support
