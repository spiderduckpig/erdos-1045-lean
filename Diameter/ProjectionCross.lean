module

public import Diameter.ProjectionForce
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Positivity
import Diameter.BuildGroup0334

/-!
# Normalized force estimate

The budgets R, D and B correspond to sums over unordered pairs. The
hypotheses use the doubled sums, with an arbitrary weight p on each pair.
For example p can vanish on the pairs which do not cross a given cut.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset

def radial (c : ℂ) : ℝ := (‖c‖-1)^2 / ‖c‖
def angular (c : ℂ) : ℝ := 2 * (1 - c.re / ‖c‖)
def sine (c : ℂ) : ℝ := c.im / ‖c‖

theorem radial_nonneg (c : ℂ) : 0 ≤ radial c := div_nonneg (sq_nonneg _) (norm_nonneg _)

theorem angular_nonneg {c : ℂ} (hc : c ≠ 0) : 0 ≤ angular c := by
  have h₀ := norm_pos_iff.mpr hc
  exact mul_nonneg zero_le_two (sub_nonneg.mpr ((div_le_one h₀).mpr (Complex.re_le_norm _)))

theorem residual_re {c : ℂ} (hc : c ≠ 0) :
    (residual c).re = c.re / ‖c‖ * radial c - angular c := by
  have hn := norm_ne_zero_iff.mpr hc
  rw [residual_eq hc, Complex.sub_re, Complex.add_re, Complex.inv_re,
    Complex.normSq_eq_norm_sq, Complex.re_ofNat, radial, angular]
  field_simp
  ring

theorem residual_norm_eq {c : ℂ} (hc : c ≠ 0) :
    ‖residual c‖ = radial c + angular c := by
  have hn := norm_ne_zero_iff.mpr hc
  rw [residual_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, radial, angular]
  simp
  field_simp
  ring

theorem radius_identity {c : ℂ} (hc : c ≠ 0) :
    ‖c‖ + 1/‖c‖ + 2 = 4 + radial c := by
  have hn := norm_ne_zero_iff.mpr hc
  unfold radial
  field_simp
  ring

variable {n : ℕ} {z w : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- The reciprocal sign for a reference array with nonnegative total linear term. -/
theorem reciprocal_sign [NeZero n] (h : Equilibrium z μ) (hz : Function.Injective z)
    (hw : Function.Injective w) (hu : ∀ i, ‖w i‖ = 1) (hl : 0 ≤ ∑ i, linear z w i) :
    (∑ i, ∑ j, (ratio z w i j).re / ‖ratio z w i j‖ * radial (ratio z w i j)) ≤
      ∑ i, ∑ j, angular (ratio z w i j) := by
  have hd := sum_nonneg (s := univ) (fun i _ => defect_nonneg h hz hw hu i)
  rw [total_defect h hz] at hd
  simp only [error, residual_re (ratio_ne_zero hz hw _ _), sum_sub_distrib] at hd
  linarith only [hd, hl]

private theorem cauchy₂ {a f g : Fin n → Fin n → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (hg : ∀ i j, 0 ≤ g i j)
    (ha : ∀ i j, (a i j)^2 ≤ f i j * g i j) :
    (∑ i, ∑ j, a i j)^2 ≤ (∑ i, ∑ j, f i j) * (∑ i, ∑ j, g i j) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => sum_nonneg fun j _ => hf i j)
    (fun i _ => sum_nonneg fun j _ => hg i j) ?_
  exact fun i _ => sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun j _ => hf i j) (fun j _ => hg i j) (fun j _ => ha i j)

theorem crossError_le (hz : Function.Injective z) (hw : Function.Injective w)
    (η : Fin n → ℝ) (p : Fin n → Fin n → ℝ) {R V B : ℝ}
    (hr : 0 ≤ R) (hv : 0 ≤ V) (hb : 0 ≤ B)
    (hR : ∑ i, ∑ j, radial (ratio z w i j) ≤ 2 * R)
    (hV : ∀ i j, ‖ratio z w i j‖ + 1/‖ratio z w i j‖ + 2 ≤ V)
    (hB : ∑ i, ∑ j, (p i j * sine (ratio z w i j))^2 ≤ 2 * B)
    (hp : ∀ i j, η i ≠ η j → |cot w i j| ≤ n / Real.pi * p i j) :
    crossError z w η ≤ n * (2 / Real.pi * Real.sqrt (V * R * B)) := by
  let f (i j : Fin n) := radial (ratio z w i j)
  let g (i j : Fin n) := ((n:ℝ) / Real.pi)^2 * V * (p i j * sine (ratio z w i j))^2
  have hg (i j : Fin n) : 0 ≤ g i j := by unfold g; positivity
  have h₁ : (crossError z w η)^2 ≤ (∑ i, ∑ j, f i j) * ∑ i, ∑ j, g i j := by
    apply cauchy₂ (fun _ _ => radial_nonneg _) hg
    intro i j
    split
    · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact mul_nonneg (radial_nonneg _) (hg _ _)
    · rename_i hne
      have ht := pow_le_pow_left₀ (abs_nonneg _) (hp i j hne) 2
      have hc := ratio_ne_zero hz hw i j
      rw [mul_pow, sq_abs (error z w i j).im]
      refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
      rw [error, residual_im_sq hc]
      have hm := mul_le_mul_of_nonneg_left (hV i j) (radial_nonneg (ratio z w i j))
      have h₀ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm (sq_nonneg (sine (ratio z w i j))))
        (sq_nonneg ((n:ℝ) / Real.pi * p i j))
      unfold g sine
      unfold radial sine at h₀
      unfold radial
      linarith only [h₀]
  have h₂ : ∑ i, ∑ j, g i j ≤ ((n:ℝ) / Real.pi)^2 * V * (2*B) := by
    simp only [g, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have h₃ := h₁.trans (mul_le_mul hR h₂ (sum_nonneg fun i _ => sum_nonneg fun j _ => hg i j)
    (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact h₃.trans_eq (by ring)

theorem normalized_force_bound [NeZero n] (h : Equilibrium z μ) (hz : Function.Injective z)
    (hw : Function.Injective w) (hu : ∀ i, ‖w i‖ = 1) (hl : 0 ≤ ∑ i, linear z w i)
    (a b : Fin n) (p : Fin n → Fin n → ℝ) {R D V B : ℝ}
    (hr : 0 ≤ R) (hv : 0 ≤ V) (hb : 0 ≤ B)
    (hR : ∑ i, ∑ j, radial (ratio z w i j) ≤ 2 * R)
    (hD : ∑ i, ∑ j, angular (ratio z w i j) ≤ 2 * D)
    (hV : ∀ i j, ‖ratio z w i j‖ + 1/‖ratio z w i j‖ + 2 ≤ V)
    (hB : ∑ i, ∑ j, (p i j * sine (ratio z w i j))^2 ≤ 2 * B)
    (hp : ∀ i j, cutSign a b i ≠ cutSign a b j →
      |cot w i j| ≤ n / Real.pi * p i j) :
    |cutSum μ a b| / n ≤ |∑ i, cutSign a b i * linear z w i| / n +
      4 * (R + D) / n + 2 / Real.pi * Real.sqrt (V * R * B) := by
  have h₁ := cut_force_bound h hz hw hu hl a b
  simp only [error, residual_norm_eq (ratio_ne_zero hz hw _ _), sum_add_distrib] at h₁
  have h₂ := crossError_le hz hw (cutSign a b) p hr hv hb hR hV hB hp
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [← add_div, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  linarith only [h₁, h₂, hR, hD]

end Erdos1045.Projection
