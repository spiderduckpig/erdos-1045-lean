module

public import Diameter.StationaryKKT
import Diameter.BuildAfterSaturationSineCertificate

/-! # Cancellation of first-order terms at a stationary root -/

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Erdos1045.Stationary

variable {n : ℕ} {e : Edges n} {w : Fin n → ℂ} {y : State n}

theorem force_eq_zero (hy : kkt e w y = 0) (i : Fin n) : force e w y i = 0 := by
  have h := congrArg (fun v => points v i) hy
  exact h

theorem contact_eq_two (hy : kkt e w y = 0) (k : Fin n) :
    ‖chord (points y) (e k)‖ = 2 := by
  have h := congrArg (fun v => weights v k) hy
  change 1 - ‖chord (points y) (e k)‖ ^ 2 / 4 = 0 at h
  nlinarith [norm_nonneg (chord (points y) (e k))]

theorem gauge_eq_zero (hy : kkt e w y = 0) (k : Fin 3) :
    gaugeRow w (points y) k = 0 := congrArg (fun v => gauges v k) hy

theorem gaugeRow_zero (w z : Fin n → ℂ) :
    gaugeRow w z 0 = -(∑ i, z i).re := by simp [gaugeRow, frame]

theorem gaugeRow_one (w z : Fin n → ℂ) :
    gaugeRow w z 1 = -(∑ i, z i).im := by simp [gaugeRow, frame]

theorem gaugeRow_two (w z : Fin n → ℂ) :
    gaugeRow w z 2 = -∑ i, (z i * conj (w i)).im := by
  unfold gaugeRow
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [frame, mul_re, mul_im]
  ring

theorem sum_points_eq_zero (hy : kkt e w y = 0) : ∑ i, points y i = 0 := by
  have h₀ := gauge_eq_zero hy 0
  have h₁ := gauge_eq_zero hy 1
  rw [gaugeRow_zero, neg_eq_zero] at h₀
  rw [gaugeRow_one, neg_eq_zero] at h₁
  exact Complex.ext h₀ h₁

theorem rotation_eq_zero (hy : kkt e w y = 0) :
    ∑ i, (points y i * conj (w i)).im = 0 := by
  simpa only [gaugeRow_two, neg_eq_zero] using gauge_eq_zero hy 2

private theorem pair_sums (f : Fin n → Fin n → ℝ) (hf : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j ∈ Finset.Iio i, (f i j + f j i) := by
  have hi (i : Fin n) : Finset.Iio i = Finset.univ.filter (fun j => j < i) := by
    ext j
    simp
  simp_rw [Finset.sum_add_distrib, hi, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst j; simp [hf]
  · simp [h, h.not_gt]

theorem logForce_pairing (z x : Fin n → ℂ) :
    ∑ i, (x i * conj (logForce z i)).re =
      ∑ i, ∑ j ∈ Finset.Iio i, 2 * ((x i - x j) / (z i - z j)).re := by
  simp only [logForce, map_sum, conj_conj, Finset.mul_sum, re_sum]
  rw [pair_sums (fun i j => (x i * (2 / (z i - z j))).re) (by intro i; simp)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : x i * (2 / (z i - z j)) + x j * (2 / (z j - z i)) =
      2 * ((x i - x j) / (z i - z j)) := by
    rw [← neg_sub (z i) (z j), div_neg]
    ring
  rw [← add_re, h, two_mul, add_re, two_mul]

private theorem scatter_pairing (x : Fin n → ℂ) (p : Fin n × Fin n) (v : ℂ) :
    ∑ i, (x i * conj (scatter p v i)).re = (chord x p * conj v).re := by
  simp only [scatter, map_sub, apply_ite (starRingEnd ℂ), map_zero, mul_sub, mul_ite, mul_zero,
    sub_re, apply_ite Complex.re, zero_re, Finset.sum_sub_distrib]
  simp [chord, sub_mul]

theorem contactForce_pairing (e : Edges n) (z x : Fin n → ℂ) (l : Fin n → ℝ) :
    ∑ i, (x i * conj (contactForce e z l i)).re =
      ∑ k, l k * ((chord z (e k)).re * (chord x (e k)).re +
        (chord z (e k)).im * (chord x (e k)).im) / 2 := by
  simp only [contactForce, map_sum, Finset.mul_sum, re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scatter_pairing]
  simp [Complex.div_re, Complex.div_im, mul_re, mul_im, normSq_apply]
  ring

theorem gaugeForce_pairing (w x : Fin n → ℂ) (g : Fin 3 → ℝ) :
    ∑ i, (x i * conj (gaugeForce w g i)).re = -∑ k, g k * gaugeRow w x k := by
  simp only [gaugeForce, map_sum, Finset.mul_sum, re_sum, gaugeRow, mul_neg,
    Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp [mul_re, mul_im]
  ring

/-- The three gauge multipliers account for the entire linear residual. -/
theorem stationary_linear (hy : kkt e w y = 0) (x : Fin n → ℂ) :
    (∑ i, ∑ j ∈ Finset.Iio i, 2 * ((x i - x j) / (points y i - points y j)).re) =
      (∑ k, weights y k * ((chord (points y) (e k)).re * (chord x (e k)).re +
        (chord (points y) (e k)).im * (chord x (e k)).im) / 2) +
      gauges y 0 * (∑ i, x i).re + gauges y 1 * (∑ i, x i).im +
      gauges y 2 * (∑ i, (x i * conj (w i)).im) := by
  have h : ∑ i, (x i * conj (force e w y i)).re = 0 := by simp [force_eq_zero hy]
  simp only [force, map_sub, mul_sub, sub_re, Finset.sum_sub_distrib] at h
  rw [logForce_pairing, contactForce_pairing, gaugeForce_pairing, Fin.sum_univ_three,
    gaugeRow_zero, gaugeRow_one, gaugeRow_two] at h
  linarith only [h]

theorem stationary_linear_of_gauges (hy : kkt e w y = 0) (x : Fin n → ℂ)
    (h₁ : ∑ i, x i = 0) (h₂ : ∑ i, (x i * conj (w i)).im = 0) :
    (∑ i, ∑ j ∈ Finset.Iio i, 2 * ((x i - x j) / (points y i - points y j)).re) =
      ∑ k, weights y k * ((chord (points y) (e k)).re * (chord x (e k)).re +
        (chord (points y) (e k)).im * (chord x (e k)).im) / 2 := by
  rw [stationary_linear hy, h₁, h₂]
  simp

end Erdos1045.Stationary
