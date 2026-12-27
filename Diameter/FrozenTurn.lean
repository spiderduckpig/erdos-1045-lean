module

public import Diameter.Defs
public import Diameter.FrozenProduct
public import Diameter.WordEdgePhase
public import Diameter.FourierEdge
import Diameter.BuildAfterBoxSampleP

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Word (cis cis_add cis_neg cis_ne_zero)
open Erdos1045.Spectral (w w_add chord phase w_natCast sine)

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cis_re (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re _
theorem cis_im (x : ℝ) : (cis x).im = sin x := Complex.exp_ofReal_mul_I_im _

theorem cis_sum (x : ℝ) : cis x + cis (-x) = 2 * (cos x : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, cis_re, Real.cos_neg, two_mul, Complex.ofReal_re]
  · simp only [Complex.add_im, cis_im, Real.sin_neg, two_mul, Complex.ofReal_im]
    ring

theorem cis_diff (x : ℝ) : cis x - cis (-x) = 2 * (sin x : ℂ) * Complex.I := by
  rw [cis_neg, Complex.ofReal_sin, Complex.two_sin, neg_mul, Complex.exp_neg,
      mul_assoc _ Complex.I Complex.I, Complex.I_mul_I, mul_neg_one, neg_sub, cis]

def midpoint (x y : ℝ) := (x + y) / 2
def halfTurn (a x y : ℝ) := a + (y - x) / 2

theorem turn_factors (w : ℂ) (a x y : ℝ) :
    w * (cis a * cis a) * cis y = w * cis a * cis (midpoint x y) * cis (halfTurn a x y) ∧
    w * cis x = w * cis a * cis (midpoint x y) * cis (-(halfTurn a x y)) := by
  constructor <;> simp only [mul_assoc, ← cis_add]
  · rw [show a + a + y = a + midpoint x y + halfTurn a x y by
      unfold midpoint halfTurn; ring]
  · rw [show a + midpoint x y + -halfTurn a x y = x by unfold midpoint halfTurn; ring]

theorem turn_sum (w : ℂ) (a x y : ℝ) :
    w * (cis a * cis a) * cis y + w * cis x =
      w * cis a * cis (midpoint x y) * (2 * (cos (halfTurn a x y) : ℂ)) := by
  rw [(turn_factors w a x y).1, (turn_factors w a x y).2, ← mul_add, cis_sum]

theorem turn_diff (w : ℂ) (a x y : ℝ) :
    w * (cis a * cis a) * cis y - w * cis x =
      w * cis a * cis (midpoint x y) * (2 * (sin (halfTurn a x y) : ℂ) * Complex.I) := by
  rw [(turn_factors w a x y).1, (turn_factors w a x y).2, ← mul_sub, cis_diff]

variable {n : ℕ} [NeZero n]

def direction (θ : ZMod n → ℝ) (i : ZMod n) : ℂ := w i * cis (θ i)

theorem w_step (i : ZMod n) (k : ℕ) :
    w (i + (k : ZMod n)) = w i * (cis (π * k / n) * cis (π * k / n)) := by
  rw [w_add, w_natCast]
  rfl

theorem w_step_diff (i : ZMod n) (k : ℕ) :
    w (i + (k : ZMod n)) - w i =
      w i * cis (π * k / n) * (2 * (sin (π * k / n) : ℂ) * Complex.I) := by
  rw [w_step, ← cis_diff, cis_neg]
  have h := cis_ne_zero (π * k / n)
  field_simp

theorem chord_direction (θ : ZMod n → ℝ) (i : ZMod n) {k : ℕ} (hk : 0 < k) (hkn : k < n) :
    chord (direction θ) (k : ZMod n) i =
      ((sin (halfTurn (π * k / n) (θ i) (θ (i + k))) / sin (π * k / n) : ℝ) : ℂ) *
        cis (midpoint (θ i) (θ (i + k))) := by
  have hw := Erdos1045.Spectral.w_ne_zero i
  have hc := cis_ne_zero (π * k / n)
  have hi := Complex.I_ne_zero
  have hs : (sin (π * k / n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Erdos1045.Spectral.sine_pos hk hkn).ne'
  rw [chord, direction, direction, w_step_diff, w_step, turn_diff, Complex.ofReal_div]
  field_simp

omit [NeZero n] in
theorem applied_omega {x y : ℝ} (hn : 0 < (n : ℝ)) :
    applied n ((n : ℝ) / 2 * (y - x)) = halfTurn (π / n) x y := by
  unfold applied halfTurn
  field_simp

theorem direction_one (hn : 1 < n) (θ : ZMod n → ℝ) (i : ZMod n) :
    Direction n (midpoint (θ i) (θ (i + 1))) ((n : ℝ) / 2 * (θ (i + 1) - θ i))
      (chord (direction θ) 1 i) := by
  have h₁ := chord_direction θ i (by decide) hn
  have h₂ : 0 < sin (π / n) := by
    simpa only [sine, Nat.cast_one, mul_one] using Erdos1045.Spectral.sine_pos (by decide) hn
  have h₃ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [Nat.cast_one, mul_one] at h₁
  rw [h₁]
  constructor <;>
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, cis_re, cis_im, applied_omega h₃] <;>
    field_simp

end Erdos1045.Frozen
