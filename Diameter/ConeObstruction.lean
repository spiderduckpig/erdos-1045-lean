module

public import Diameter.Cone
public import Diameter.ConeEntropy
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real
open scoped ComplexConjugate

/-- Uniform length bounds on the first reference chord. -/
theorem first_sine_bounds {n : ℝ} (hn : 16 ≤ n) :
    0 < sin (π / n) ∧ sin (π / n) ≤ 0.2 ∧ 3.11 ≤ n * sin (π / n) := by
  have hn0 : 0 < n := by linarith
  have ha : 0 < π / n := by positivity
  have hb : π / n ≤ 0.2 := (div_le_iff₀ hn0).mpr (by linarith [pi_lt_d2])
  have hc := (sq_le_sq₀ ha.le (show (0 : ℝ) ≤ 0.2 by norm_num)).mpr hb
  have hd : 0.993 * (π / n) ≤ sin (π / n) := by
    nlinarith only [sin_gt_sub_cube ha, ha, mul_le_mul_of_nonneg_right hc ha.le]
  refine ⟨lt_of_lt_of_le (by positivity) hd, (sin_le ha.le).trans hb, ?_⟩
  have he := mul_le_mul_of_nonneg_left hd hn0.le
  rw [mul_left_comm n, mul_div_cancel₀ _ hn0.ne'] at he
  linarith [pi_gt_d2]

private theorem edge_lengths {x y s : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hu : phi (x / (2 * s)) + phi (y / (2 * s)) ≤ 0.09) :
    x ≤ 3 * s ∧ y ≤ 3 * s ∧ 4 * s ^ 2 * 0.72 ^ 2 ≤ x * y := by
  have hs' : 0 < 2 * s := by positivity
  obtain ⟨hx', hy', hxy⟩ := edge_bounds (div_pos hx hs') (div_pos hy hs') hu
  rw [div_lt_iff₀ hs'] at hx' hy'
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hs' hs')] at hxy
  exact ⟨by linarith, by linarith, by nlinarith only [hxy]⟩

/-- One cost comparison works for all n ≥ 16. -/
theorem uniform_cost {n s : ℝ} (hn : 16 ≤ n) (hs : 0 < s)
    (hsize : s ≤ 0.2) (hlength : 3.11 ≤ n * s) :
    9.5 < n ^ 2 / 4 * (2 * (4 * s ^ 2 * 0.72 ^ 2) * (1 - (3 * s) ^ 2 / 8)) := by
  have hn0 : 0 < n := by linarith
  have ha : 3.11 ^ 2 ≤ (n * s) ^ 2 :=
    (sq_le_sq₀ (by norm_num) (by positivity)).mpr hlength
  have hb : 0.955 ≤ 1 - (3 * s) ^ 2 / 8 :=
    by nlinarith only [(sq_le_sq₀ hs.le (show (0 : ℝ) ≤ 0.2 by norm_num)).mpr hsize]
  have hc := mul_le_mul ha hb (by norm_num) (sq_nonneg _)
  nlinarith only [hc]

/-- A diameter spanning the two adjacent edges and one opposite chord
forces n times the alignment deficit to exceed 9.5. -/
theorem obstruction {A B C D : ℂ} {n d : ℝ} (hn : 16 ≤ n)
    (hCD : ‖D - C‖ = 2) (hAC : 0 < ‖A - C‖) (hBD : 0 < ‖B - D‖)
    (hAD : ‖A - D‖ ≤ 2) (hBC : ‖B - C‖ ≤ 2)
    (hside : 0 ≤ (conj (D - C) * (A - C)).im * (conj (D - C) * (B - C)).im)
    (hdef : n / 4 * (4 - ‖A - B‖ ^ 2) ≤ d)
    (hu : phi (‖A - C‖ / (2 * sin (π / n))) + phi (‖B - D‖ / (2 * sin (π / n))) ≤ 0.09) :
    9.5 < n * d := by
  have hn0 : 0 < n := by linarith
  obtain ⟨hs, hsize, hlength⟩ := first_sine_bounds hn
  obtain ⟨hx, hy, hxy⟩ := edge_lengths hs hAC hBD hu
  have hR : 3 * sin (π / n) ≤ 1 := by linarith
  have h := contact_cost hCD hAC hBD hAD hBC hside hx hy hR
  have hmul : 0 ≤ 1 - (3 * sin (π / n)) ^ 2 / 8 := by
    nlinarith only [(sq_le_sq₀ (by positivity) (show (0 : ℝ) ≤ 1 by norm_num)).mpr hR]
  have h' := mul_le_mul_of_nonneg_right hxy hmul
  have h'' : 2 * (4 * sin (π / n) ^ 2 * 0.72 ^ 2) * (1 - (3 * sin (π / n)) ^ 2 / 8)
      ≤ 4 - ‖A - B‖ ^ 2 := by linarith only [h, h']
  apply lt_of_lt_of_le (uniform_cost hn hs hsize hlength)
  exact (mul_le_mul_of_nonneg_left h'' (by positivity : 0 ≤ n ^ 2 / 4)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hdef hn0.le])

end Erdos1045.Cone
