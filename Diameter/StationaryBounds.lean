module

public import Diameter.StationaryKKT
import Diameter.BuildAfterSaturationSineDecode

/-! # Two-point remainders for the reciprocal chord and the diameter constraint -/

@[expose] public section

noncomputable section

open Complex Metric
open scoped ComplexConjugate

namespace Erdos1045.Stationary

variable {n : ℕ}

/-- The closed coordinate cube bounds each complex displacement. -/
theorem norm_points_le (x : State n) (i : Fin n) : ‖points x i‖ ≤ 2 * ‖x‖ := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact add_le_add (norm_le_pi_norm x (.inl (i,false))) (norm_le_pi_norm x (.inl (i,true)))

theorem chord_sub (x y : State n) (p : Fin n × Fin n) :
    chord (points (x - y)) p = chord (points x) p - chord (points y) p := by
  simp only [chord, points_sub]
  abel

theorem norm_chord_sub_le (x y : State n) (p : Fin n × Fin n) :
    ‖chord (points x) p - chord (points y) p‖ ≤ 4 * ‖x - y‖ := by
  rw [← chord_sub, chord]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (norm_points_le _ _) (norm_points_le _ _)).trans (by linarith)

theorem norm_chord_sub_le_of_mem {c x : State n} {h : ℝ}
    (hx : x ∈ closedBall c h) (p : Fin n × Fin n) :
    ‖chord (points x) p - chord (points c) p‖ ≤ 4 * h := by
  rw [mem_closedBall, dist_eq_norm] at hx
  exact (norm_chord_sub_le _ _ _).trans (by linarith)

/-- Separation is needed only at the proposed center. -/
def Separated (c : State n) (r : ℝ) : Prop :=
  ∀ i j, i ≠ j → r ≤ ‖points c i - points c j‖

theorem Separated.cube {c x : State n} {h r : ℝ} (hs : Separated c r)
    (hx : x ∈ closedBall c h) : Separated x (r - 4 * h) := by
  intro i j hij
  have hdist := norm_chord_sub_le_of_mem hx (i,j)
  have hi := hs i j hij
  have ht := norm_sub_norm_le (points c i - points c j) (points x i - points x j)
  rw [norm_sub_rev (points c i - points c j) (points x i - points x j)] at ht
  change ‖points x i - points x j - (points c i - points c j)‖ ≤ 4 * h at hdist
  linarith

theorem Separated.injective {c : State n} {r : ℝ} (hs : Separated c r)
    (hr : 0 < r) : Function.Injective (points c) := by
  intro i j hij
  by_contra h
  have hi := hs i j h
  rw [hij, sub_self, norm_zero] at hi
  exact hr.not_ge hi

private theorem norm_triple_div_le {p q c t : ℂ} {h : ℝ}
    (hp : 1/50 ≤ ‖p‖) (hq : 1/50 ≤ ‖q‖) (hc : 1/50 ≤ ‖c‖) (ht : ‖t‖ ≤ 4 * h) :
    ‖t / (p * q * c)‖ ≤ 500000 * h := by
  have hh : 0 ≤ h := by linarith [norm_nonneg t]
  have hd : 1/125000 ≤ ‖p‖ * ‖q‖ * ‖c‖ := by
    calc
      (1:ℝ)/125000 = 1/50 * (1/50) * (1/50) := by norm_num
      _ ≤ _ := by gcongr
  rw [norm_div, norm_mul, norm_mul, div_le_iff₀ (by linarith : 0 < ‖p‖ * ‖q‖ * ‖c‖)]
  nlinarith only [ht, mul_le_mul_of_nonneg_left hd hh]

/-- An exact divided difference avoids estimating derivatives along the segment. -/
theorem reciprocal_remainder {p q c : ℂ} {h d : ℝ}
    (hp : 1/50 ≤ ‖p‖) (hq : 1/50 ≤ ‖q‖) (hc : 1/50 ≤ ‖c‖)
    (hpc : ‖p - c‖ ≤ 4 * h) (hqc : ‖q - c‖ ≤ 4 * h) (hpq : ‖p - q‖ ≤ 4 * d) :
    ‖2 / p - 2 / q - (-2 * (p - q) / c ^ 2)‖ ≤ 8000000 * h * d := by
  have hpn : p ≠ 0 := norm_pos_iff.mp (by linarith)
  have hqn : q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcn : c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : 0 ≤ d := by linarith [norm_nonneg (p-q)]
  have hid : 2 / p - 2 / q - (-2 * (p - q) / c ^ 2) =
      2 * (p - q) * ((p - c) / (p * c * c) + (q - c) / (p * q * c)) := by
    field_simp
    ring
  rw [hid, norm_mul, norm_mul, norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hpq (by norm_num : (0:ℝ) ≤ 2))
    ((norm_add_le _ _).trans (add_le_add (norm_triple_div_le hp hc hc hpc)
      (norm_triple_div_le hp hq hc hqc))) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- First variation of the multiplier row, with the exact polarized square remainder. -/
theorem diameter_remainder {p q c : ℂ} {h d : ℝ}
    (hpc : ‖p - c‖ ≤ 4 * h) (hqc : ‖q - c‖ ≤ 4 * h) (hpq : ‖p - q‖ ≤ 4 * d) :
    |(1 - ‖p‖ ^ 2 / 4) - (1 - ‖q‖ ^ 2 / 4) - (-( (p - q) * conj c).re / 2)| ≤
      8 * h * d := by
  have hd : 0 ≤ d := by linarith [norm_nonneg (p-q)]
  have hid : (1 - ‖p‖ ^ 2 / 4) - (1 - ‖q‖ ^ 2 / 4) - (-((p - q) * conj c).re / 2) =
      -((p - q) * conj ((p - c) + (q - c))).re / 4 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, mul_re, conj_re, conj_im,
      sub_re, sub_im, add_re, add_im]
    ring
  rw [hid, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine (div_le_div_of_nonneg_right (abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [norm_mul, norm_conj]
  have hm := mul_le_mul hpq ((norm_add_le _ _).trans (add_le_add hpc hqc))
    (norm_nonneg _) (by positivity)
  linarith only [hm]

/-- Bilinear contact forces vary in both the multiplier and the chord. -/
theorem contact_remainder {p q c : ℂ} {a b l h d : ℝ}
    (hpc : ‖p - c‖ ≤ 4 * h) (hpq : ‖p - q‖ ≤ 4 * d)
    (hab : |a - b| ≤ d) (hbl : |b - l| ≤ h) :
    ‖(a : ℂ) * p / 2 - (b : ℂ) * q / 2 -
      ((l : ℂ) * (p - q) / 2 + ((a-b : ℝ) : ℂ) * c / 2)‖ ≤ 4 * h * d := by
  have hh := (abs_nonneg _).trans hbl
  have hd := (abs_nonneg _).trans hab
  have hid : (a : ℂ) * p / 2 - (b : ℂ) * q / 2 -
      ((l : ℂ) * (p - q) / 2 + ((a-b : ℝ) : ℂ) * c / 2) =
      (((a-b : ℝ) : ℂ) * (p-c) + ((b-l : ℝ) : ℂ) * (p-q)) / 2 := by
    simp only [ofReal_sub]
    ring
  rw [hid, norm_div, norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₁ := mul_le_mul hab hpc (norm_nonneg _) hd
  have h₂ := mul_le_mul hbl hpq (norm_nonneg _) hh
  linarith only [h₁, h₂]

end Erdos1045.Stationary
