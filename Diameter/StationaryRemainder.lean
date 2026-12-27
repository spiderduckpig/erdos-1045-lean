module

public import Diameter.StationaryBounds

/-! # Uniform variation of the stationary equations on the full cube -/

@[expose] public section

noncomputable section

open Complex Metric Matrix
open scoped ComplexConjugate

namespace Erdos1045.Stationary

variable {n : ℕ} {c x y : State n} {h : ℝ}

private theorem sum_norm_bound (f : Fin n → ℂ) {a : ℝ} (hf : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ n * a := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f i‖) a (fun i _ => hf i))

theorem logForce_remainder (hh : 0 ≤ h) (hs : ∀ z ∈ closedBall c h, Separated z (1/50))
    (hx : x ∈ closedBall c h) (hy : y ∈ closedBall c h) (i : Fin n) :
    ‖logForce (points x) i - logForce (points y) i -
      dlogForce (points c) (points (x - y)) i‖ ≤ n * (8000000 * h * ‖x - y‖) := by
  simp only [logForce, dlogForce, ← Finset.sum_sub_distrib]
  apply sum_norm_bound
  intro j
  by_cases hij : i = j
  · subst j
    simp only [sub_self, mul_zero, zero_div, map_zero, norm_zero]
    positivity
  have hp := hs x hx i j hij
  have hq := hs y hy i j hij
  have hc := hs c (mem_closedBall_self hh) i j hij
  rw [← map_sub, ← map_sub, norm_conj]
  have hid : points (x - y) i - points (x - y) j =
      (points x i - points x j) - (points y i - points y j) := chord_sub x y (i,j)
  rw [hid]
  exact reciprocal_remainder hp hq hc (norm_chord_sub_le_of_mem hx (i,j))
    (norm_chord_sub_le_of_mem hy (i,j)) (norm_chord_sub_le x y (i,j))

theorem norm_scatter_le (p : Fin n × Fin n) (z : ℂ) (i : Fin n) :
    ‖scatter p z i‖ ≤ ‖z‖ := by
  unfold scatter
  split_ifs <;> simp

theorem scatter_sub (p : Fin n × Fin n) (z v : ℂ) (i : Fin n) :
    scatter p z i - scatter p v i = scatter p (z - v) i := by
  unfold scatter
  split_ifs <;> abel

theorem scatter_add (p : Fin n × Fin n) (z v : ℂ) (i : Fin n) :
    scatter p z i + scatter p v i = scatter p (z + v) i := by
  unfold scatter
  split_ifs <;> abel

theorem contactForce_remainder (e : Edges n) (hx : x ∈ closedBall c h)
    (hy : y ∈ closedBall c h) (i : Fin n) :
    ‖contactForce e (points x) (weights x) i - contactForce e (points y) (weights y) i -
      (contactForce e (points (x - y)) (weights c) i +
        contactForce e (points c) (weights (x - y)) i)‖ ≤ n * (4 * h * ‖x - y‖) := by
  simp only [contactForce, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply sum_norm_bound
  intro j
  rw [scatter_sub, scatter_add, scatter_sub, chord_sub, weights_sub]
  refine (norm_scatter_le _ _ _).trans (contact_remainder
    (norm_chord_sub_le_of_mem hx (e j)) (norm_chord_sub_le x y (e j)) ?_ ?_)
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (x - y) (.inr (.inl j))
  · rw [mem_closedBall, dist_eq_norm] at hy
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (y - c) (.inr (.inl j))).trans hy

theorem gaugeForce_sub (w : Fin n → ℂ) (x y : State n) (i : Fin n) :
    gaugeForce w (gauges (x - y)) i = gaugeForce w (gauges x) i - gaugeForce w (gauges y) i := by
  simp only [gaugeForce, gauges_sub, ofReal_sub, sub_mul, Finset.sum_sub_distrib]

theorem gaugeRow_sub (w : Fin n → ℂ) (x y : State n) (k : Fin 3) :
    gaugeRow w (points (x - y)) k = gaugeRow w (points x) k - gaugeRow w (points y) k := by
  simp only [gaugeRow, points_sub, sub_mul, sub_re, Finset.sum_sub_distrib]
  abel

theorem force_remainder (e : Edges n) (w : Fin n → ℂ)
    (hn : n ≤ 126) (hh : 0 ≤ h) (hs : ∀ z ∈ closedBall c h, Separated z (1/50))
    (hx : x ∈ closedBall c h) (hy : y ∈ closedBall c h) (i : Fin n) :
    ‖force e w x i - force e w y i - dforce e w c (x - y) i‖ ≤
      1100000000 * h * ‖x - y‖ := by
  have hid : force e w x i - force e w y i - dforce e w c (x - y) i =
      (logForce (points x) i - logForce (points y) i -
        dlogForce (points c) (points (x - y)) i) -
      (contactForce e (points x) (weights x) i - contactForce e (points y) (weights y) i -
        (contactForce e (points (x - y)) (weights c) i +
         contactForce e (points c) (weights (x - y)) i)) := by
    simp only [force, dforce, gaugeForce_sub]
    abel
  rw [hid]
  refine (norm_sub_le _ _).trans ((add_le_add (logForce_remainder hh hs hx hy i)
    (contactForce_remainder e hx hy i)).trans ?_)
  have hn' : (n : ℝ) ≤ 126 := by exact_mod_cast hn
  have ha : 0 ≤ h * ‖x - y‖ := mul_nonneg hh (norm_nonneg _)
  linarith only [ha, mul_le_mul_of_nonneg_right hn' ha]

theorem kkt_remainder (e : Edges n) (w : Fin n → ℂ)
    (hn : n ≤ 126) (hh : 0 ≤ h) (hs : ∀ z ∈ closedBall c h, Separated z (1/50))
    (hx : x ∈ closedBall c h) (hy : y ∈ closedBall c h) :
    ‖kkt e w x - kkt e w y - dkkt e w c (x - y)‖ ≤ 1100000000 * h * ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
  rintro (⟨i, b⟩ | (k | k))
  · have hi := force_remainder e w hn hh hs hx hy i
    cases b
    · rw [Real.norm_eq_abs]
      exact (abs_re_le_norm _).trans hi
    · rw [Real.norm_eq_abs]
      exact (abs_im_le_norm _).trans hi
  · rw [Real.norm_eq_abs]
    change |(1 - ‖chord (points x) (e k)‖ ^ 2 / 4) -
      (1 - ‖chord (points y) (e k)‖ ^ 2 / 4) -
      (-(chord (points (x-y)) (e k) * conj (chord (points c) (e k))).re / 2)| ≤ _
    rw [chord_sub]
    refine (diameter_remainder (norm_chord_sub_le_of_mem hx (e k))
      (norm_chord_sub_le_of_mem hy (e k)) (norm_chord_sub_le x y (e k))).trans ?_
    gcongr
    norm_num
  · change ‖gaugeRow w (points x) k - gaugeRow w (points y) k -
      gaugeRow w (points (x-y)) k‖ ≤ _
    rw [gaugeRow_sub, sub_self, norm_zero]
    positivity

end Erdos1045.Stationary
