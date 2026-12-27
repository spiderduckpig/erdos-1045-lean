module

public import Diameter.FourierSpeeds
public import Diameter.FourierPairEstimates
public import Diameter.WordEdgePhase
import Diameter.BuildAfterConeDualSums

/-!
# Product differences for rotating chords
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Real Finset
open Word (cis)
open Tail (ratios realList Pair)
open Frozen (sizeSq)

theorem phase_dist_one (x : ℝ) : ‖cis x - 1‖ ≤ |x| := by
  have hs := Frozen.sq_norm (cis x)
  rw [cis, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re] at hs
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [Frozen.sq_norm, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sq_abs, cis, Complex.exp_ofReal_mul_I_re]
  linarith only [hs, one_sub_sq_div_two_le_cos (x := x)]

theorem phase_dist (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  have he : cis x - cis y = (cis (x-y) - 1) * cis y := by
    rw [sub_mul, ← Word.cis_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, show ‖cis y‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  exact phase_dist_one _

variable {n : ℕ} [NeZero n] {θ η : ZMod n → ℝ} {T B : ℝ}

private theorem prod_difference (x y u v d : ℂ) :
    ‖(x*u-y*v)/d‖ ≤ ‖u‖ * ‖(x-y)/d‖ + ‖y‖ * (‖u-v‖ / ‖d‖) := by
  rw [show (x*u-y*v)/d = u*((x-y)/d) + y*((u-v)/d) by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]; ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_div (u-v)]

theorem angle_pointwise (ht : ∀ i, |θ i| ≤ T) (a i : ZMod n) :
    ‖chord (angleField θ) a i‖ ≤ T + ‖chord (realList θ) a i‖ := by
  have hd : ‖(w (i+a) - w i)/(w (i+a) - w i)‖ ≤ 1 := by
    by_cases hz : w (i+a) - w i = 0
    · simp [hz]
    · rw [div_self hz, norm_one]
  have hh := prod_difference (w (i+a)) (w i) (cis (θ (i+a)) - 1) (cis (θ i) - 1)
    (w (i+a) - w i)
  have eq (j : ZMod n) : angleField θ j = w j * (cis (θ j) - 1) := by
    rw [angleField, cis, mul_sub, mul_one]
  rw [chord, eq, eq]
  refine hh.trans ?_
  rw [norm_w, one_mul, sub_sub_sub_cancel_right, chord, realList, realList,
    ← Complex.ofReal_sub, norm_div ((↑(θ (i+a)-θ i) : ℂ)), Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hd).trans
    ((phase_dist_one _).trans (ht _)))
    (div_le_div_of_nonneg_right (phase_dist _ _) (norm_nonneg _))

theorem velocity_pointwise (ht : ∀ i, |θ i| ≤ T) (hb : ∀ i, |η i| ≤ B)
    (p : Pair n) :
    ‖(ratios (velocity θ η) - ratios (tangent η)) p‖ ≤
      T * ‖ratios (tangent η) p‖ + B * ‖ratios (realList θ) p‖ := by
  let a := p.val.1
  let i := p.val.2
  have eq (j : ZMod n) : velocity θ η j - tangent η j =
      tangent η j * (cis (θ j) - 1) := by
    rw [velocity, cis, mul_sub, mul_one]
  change ‖chord (velocity θ η) a i - chord (tangent η) a i‖ ≤ _
  rw [← chord_sub, chord, eq, eq]
  refine (prod_difference _ _ _ _ _).trans ?_
  have hy : ‖tangent η i‖ = |η i| := by
    rw [tangent, norm_mul, norm_mul, Complex.norm_I, norm_w, one_mul, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hy, sub_sub_sub_cancel_right]
  refine add_le_add (mul_le_mul_of_nonneg_right ((phase_dist_one _).trans (ht _))
    (norm_nonneg _)) (mul_le_mul (hb _) ?_ (by positivity) ((abs_nonneg _).trans (hb i)))
  rw [ratios, chord, realList, realList, norm_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (phase_dist _ _) (norm_nonneg _)

theorem accel_pointwise (θ : ZMod n → ℝ) (hb : ∀ i, |η i| ≤ B) (p : Pair n) :
    ‖ratios (accel θ η) p‖ ≤
      B * ‖ratios (velocity θ η) p‖ + B * ‖ratios (realList η) p‖ := by
  let a := p.val.1
  let i := p.val.2
  change ‖chord (accel θ η) a i‖ ≤ _
  rw [chord, accel, accel, ← sub_mul, div_eq_mul_inv, mul_right_comm _ Complex.I,
    norm_mul, Complex.norm_I, mul_one, ← div_eq_mul_inv]
  refine (prod_difference _ _ _ _ _).trans ?_
  have hy : ‖velocity θ η i‖ = |η i| := by
    rw [velocity, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, tangent, norm_mul,
      norm_mul, Complex.norm_I, norm_w, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hy, Complex.norm_real, Real.norm_eq_abs]
  refine add_le_add (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)) ?_
  rw [ratios, chord, norm_div]
  exact mul_le_mul_of_nonneg_right (hb _) (div_nonneg (norm_nonneg _) (norm_nonneg _))

end Erdos1045.Spectral
