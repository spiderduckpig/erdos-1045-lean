module

public import Diameter.StationaryLinear
public import Diameter.Secant
public import Mathlib.Algebra.BigOperators.Intervals
import Diameter.BuildAfterSaturationSineRuns

/-! # Exact force and multiplier identities at a stationary configuration -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

open Complex Finset
open scoped ComplexConjugate

variable {n : ℕ} {e : Edges n} {w : Fin n → ℂ} {y : State n}

/-- Dilation pairs each ordered logarithmic difference with one unit and
each active squared-distance equation with two units. -/
theorem sum_weights (hy : kkt e w y = 0) (hi : Function.Injective (points y)) :
    ∑ k, weights y k = ((n * (n-1) / 2 : ℕ) : ℝ) := by
  have h := stationary_linear_of_gauges hy (points y) (sum_points_eq_zero hy)
    (rotation_eq_zero hy)
  have hl (i : Fin n) :
      ∑ j ∈ Iio i, 2 * ((points y i - points y j) / (points y i - points y j)).re =
        (i.val : ℝ) * 2 := by
    calc
      _ = ∑ _j ∈ Iio i, (2:ℝ) := by
        refine sum_congr rfl fun j hj => ?_
        have hn := sub_ne_zero.mpr (hi.ne (mem_Iio.mp hj).ne')
        rw [div_self hn, one_re, mul_one]
      _ = _ := by rw [sum_const, Fin.card_Iio, nsmul_eq_mul]
  have hr (k : Fin n) :
      weights y k * ((chord (points y) (e k)).re * (chord (points y) (e k)).re +
        (chord (points y) (e k)).im * (chord (points y) (e k)).im) / 2 =
        weights y k * 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq, contact_eq_two hy]
    ring
  simp_rw [hl, hr] at h
  rw [← sum_mul, ← sum_mul] at h
  have he := mul_right_cancel₀ (show (2:ℝ) ≠ 0 by norm_num) h.symm
  rw [he, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]

/-- Infinitesimal rotations annihilate every contact term and every log term.
The orientation condition then eliminates the remaining rotation multiplier. -/
theorem gauge_rotation_zero (hy : kkt e w y = 0)
    (ho : 0 < ∑ i, (points y i * conj (w i)).re) : gauges y 2 = 0 := by
  let v (i : Fin n) := I * points y i
  have hl (i j : Fin n) : ((v i - v j) / (points y i - points y j)).re = 0 := by
    rw [show v i - v j = I * (points y i - points y j) by rw [mul_sub]]
    by_cases h : points y i - points y j = 0
    · simp [h]
    · rw [mul_div_cancel_right₀ _ h, I_re]
  have hc (k : Fin n) :
      (chord (points y) (e k)).re * (chord v (e k)).re +
      (chord (points y) (e k)).im * (chord v (e k)).im = 0 := by
    have he : chord v (e k) = I * chord (points y) (e k) := by
      rw [chord, chord, mul_sub]
    rw [he, I_mul_re, I_mul_im]
    ring
  have hv : ∑ i, v i = 0 := by
    dsimp only [v]
    rw [← Finset.mul_sum, sum_points_eq_zero hy, mul_zero]
  have hu (i : Fin n) : (v i * conj (w i)).im = (points y i * conj (w i)).re := by
    dsimp only [v]
    rw [mul_assoc, I_mul_im]
  have h := stationary_linear hy v
  simp only [hl, hc, hv, hu, mul_zero, zero_div, sum_const_zero, zero_re, zero_im, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_right ho.ne'

theorem gauges_zero (hy : kkt e w y = 0)
    (ho : 0 < ∑ i, (points y i * conj (w i)).re) : gauges y = 0 := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h₂ := gauge_rotation_zero hy ho
  have hx := stationary_linear hy (fun _ => 1)
  have hz := stationary_linear hy (fun _ => I)
  simp [chord, h₂, hn', Complex.mul_re, Complex.mul_im] at hx hz
  funext k
  fin_cases k
  · exact hx
  · exact hz
  · exact h₂

/-- In a positively oriented frame the first-variation identity holds for
every displacement without imposing either gauge on that displacement. -/
theorem balance (hy : kkt e w y = 0)
    (ho : 0 < ∑ i, (points y i * conj (w i)).re) (x : Fin n → ℂ) :
    Secant.linear (points y) x = Secant.contactLinear (points y) x e (weights y) := by
  have h := stationary_linear hy x
  rw [gauges_zero hy ho] at h
  simp only [Pi.zero_apply, zero_mul, add_zero] at h
  exact h

end Erdos1045.Stationary
