module

public import Diameter.Defs
public import Diameter.BoxModel
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterConeTwelve

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

/-- Tangent inequality with a quadratic error, without any restriction on the angle. -/
theorem cos_support (a b : ℝ) :
    cos a - sin a * (b - a) - (b - a) ^ 2 / 2 ≤ cos b := by
  let f (x : ℝ) := cos x + sin a * (x - a) + (x - a) ^ 2 / 2
  let g (x : ℝ) := -sin x + sin a + (x - a)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have h := (hasDerivAt_id' x).sub_const a
    refine (((Real.hasDerivAt_cos x).add (h.const_mul (sin a))).add
      ((h.pow 2).div_const 2)).congr_deriv ?_
    simp [g]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hl : f a ≤ f b := by
    rcases lt_trichotomy a b with h | rfl | h
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hd x)
      have hs := (abs_le.mp (Real.abs_sin_sub_sin_le t a)).2
      rw [abs_of_pos (sub_pos.mpr ht.1)] at hs
      have hg : 0 ≤ g t := by unfold g; linarith
      rw [he, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hg
      exact sub_nonneg.mp hg
    · exact le_rfl
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hd x)
      have hs := (abs_le.mp (Real.abs_sin_sub_sin_le a t)).2
      rw [abs_of_pos (sub_pos.mpr ht.2)] at hs
      have hg : g t ≤ 0 := by unfold g; linarith
      rw [he, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hg
      exact sub_nonpos.mp hg
  dsimp [f] at hl
  linarith only [hl]

theorem cos_tangent_abs (a b : ℝ) :
    |cos b - cos a + sin a * (b - a)| ≤ (b - a) ^ 2 / 2 := by
  have hu := cos_support (a + π) (b + π)
  rw [cos_add_pi, cos_add_pi, sin_add_pi, add_sub_add_right_eq_sub] at hu
  exact abs_le.mpr ⟨by linarith only [cos_support a b], by linarith only [hu]⟩

/-- Bounds simultaneously controlling the trial shrinkage and the crossing Taylor error. -/
theorem sin_scale {n : ℝ} (hn : 128 ≤ n) :
    3.14 ≤ n * sin (π / n) ∧ n * sin (π / n) ≤ 3.142 := by
  have hn₀ : 0 < n := by linarith
  have hp : 0 ≤ π / n := by positivity
  have hu : π / n ≤ 0.025 := (div_le_iff₀ hn₀).mpr (by linarith only [pi_lt_d4, hn])
  have he : n * (π / n) = π := mul_div_cancel₀ _ hn₀.ne'
  constructor
  · have hs := Real.sin_ge_sub_cube hp
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) hp
    have hm : 0.99989 * (π / n) ≤ sin (π / n) := by linarith only [hs, hl, hp]
    linarith only [mul_le_mul_of_nonneg_left hm hn₀.le, he, pi_gt_d4]
  · linarith only [mul_le_mul_of_nonneg_left (Real.sin_le hp) hn₀.le, he, pi_lt_d4]

theorem amplitude_bounds {n : ℕ} (hn : 128 ≤ n) :
    π / 2 ≤ Box.amplitude n ∧ Box.amplitude n ≤ 1.571 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  let t := π / (2 * (n : ℝ))
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 0.0123 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn', pi_lt_d4]
  have ht : t < π / 2 := by linarith only [ht₁, pi_gt_d2]
  have hid : (n : ℝ) * t = π / 2 := by unfold t; field_simp
  change π / 2 ≤ (n : ℝ) * tan t ∧ (n : ℝ) * tan t ≤ 1.571
  constructor
  · exact hid.ge.trans (mul_le_mul_of_nonneg_left (le_tan ht₀.le ht) hn₀.le)
  · have hc : 0.99992 ≤ cos t := by
      linarith only [pow_le_pow_left₀ ht₀.le ht₁ 2, one_sub_sq_div_two_le_cos (x := t)]
    rw [tan_eq_sin_div_cos, ← mul_div_assoc,
      div_le_iff₀ (by linarith only [hc] : 0 < cos t)]
    linarith only [hid, mul_le_mul_of_nonneg_left (sin_le ht₀.le) hn₀.le, hc, pi_lt_d4]

theorem amplitude_identity {n : ℕ} (hn : 128 ≤ n) :
    Box.amplitude n * (2 * sin (π / n) / n) = 2 * (1 - cos (π / n)) := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  let a := π / (2 * (n : ℝ))
  have ha : π / n = 2 * a := by unfold a; field_simp
  have hc : 0 < cos a := by
    apply Real.cos_pos_of_mem_Ioo
    have h₁ : 0 < a := by unfold a; positivity
    have h₂ : a ≤ 0.0123 := by
      unfold a
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hn', pi_lt_d4]
    constructor <;> linarith [pi_gt_d2]
  change (n : ℝ) * tan a * (2 * sin (π / n) / n) = _
  rw [ha, tan_eq_sin_div_cos, sin_two_mul, cos_two_mul]
  field_simp
  linarith only [Real.sin_sq_add_cos_sq a]

end Erdos1045.Frozen
