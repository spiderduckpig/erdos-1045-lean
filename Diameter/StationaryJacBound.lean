module

public import Diameter.StationaryDirections
import Diameter.BuildAfterStationaryFast

/-! # Uniform magnitude bounds on the Jacobian of the Cartesian equations -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

open Complex
open scoped ComplexConjugate

variable {n : ℕ} {c v : State n}

private theorem sum_bound {k : ℕ} {f : Fin k → ℂ} {r : ℝ} (h : ∀ i, ‖f i‖ ≤ r) :
    ‖∑ i, f i‖ ≤ k * r := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f i‖) r (fun i _ => h i)

theorem chord_size (x : State n) (p : Fin n × Fin n) :
    ‖chord (points x) p‖ ≤ 4 * ‖x‖ :=
  (norm_sub_le _ _).trans ((add_le_add (norm_points_le _ _) (norm_points_le _ _)).trans
    (by linarith))

theorem frame_size (k : Fin 3) (i : Fin n) :
    ‖frame (regular n) k i‖ = 1 := by
  unfold frame
  split_ifs <;> simp [norm_regular]

theorem dlog_size (hs : Separated c (21/1000)) (hv : ‖v‖ ≤ 1) (i : Fin n) :
    ‖dlogForce (points c) (points v) i‖ ≤ n * 20000 := by
  apply sum_bound
  intro j
  by_cases hij : i = j
  · simp [hij]
  have hp := hs i j hij
  have h₁ : ‖points v i - points v j‖ ≤ 4 := (chord_size v (i,j)).trans (by linarith)
  have h₂ := pow_le_pow_left₀ (by norm_num) hp 2
  rw [norm_conj, norm_div, norm_mul, norm_neg, norm_ofNat, norm_pow,
    div_le_iff₀ (by linarith only [h₂])]
  linarith only [h₁,h₂]

theorem contacts_size (e : Edges n) (x y : State n) (i : Fin n) :
    ‖contactForce e (points x) (weights y) i‖ ≤ n * (2 * ‖y‖ * ‖x‖) := by
  apply sum_bound
  intro k
  refine (norm_scatter_le _ _ _).trans ?_
  rw [norm_div, norm_mul, norm_real, norm_ofNat]
  have hl : ‖weights y k‖ ≤ ‖y‖ := norm_le_pi_norm y (.inr (.inl k))
  have h := mul_le_mul hl (chord_size x (e k)) (norm_nonneg _) (norm_nonneg _)
  linarith only [h]

theorem dforce_size (e : Edges n) (hn : n ≤ 126) (hs : Separated c (21/1000))
    (hc : ‖c‖ ≤ 1000) (hv : ‖v‖ ≤ 1) (i : Fin n) :
    ‖dforce e (regular n) c v i‖ ≤ 10^8 := by
  have hg : ‖gaugeForce (regular n) (gauges v) i‖ ≤ (3:ℕ) * (1:ℝ) := by
    apply sum_bound
    intro k
    rw [norm_mul, frame_size, norm_real, mul_one]
    exact (norm_le_pi_norm v (.inr (.inr k))).trans hv
  have hn' : (n:ℝ) ≤ 126 := by exact_mod_cast hn
  have ht := mul_le_mul hc hv (norm_nonneg _) (by norm_num)
  have ht' := mul_le_mul hn' ht (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  unfold dforce
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hg).trans ?_)
  refine (add_le_add (add_le_add (dlog_size hs hv i)
    ((norm_add_le _ _).trans (add_le_add (contacts_size e v c i) (contacts_size e c v i))))
    le_rfl).trans ?_
  norm_num
  linarith only [ht',hn']

theorem jac_size (e : Edges n) (hn : n ≤ 126) (hs : Separated c (21/1000))
    (hc : ‖c‖ ≤ 1000) (i j : Idx n) : |jac e (regular n) c i j| ≤ 10^8 := by
  let v : State n := Pi.single j 1
  have hv : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2 ?_
    intro k
    simp only [v, Pi.single_apply]
    split_ifs <;> norm_num
  rw [jac_apply]
  rcases i with ⟨i, _ | _⟩ | (k | k)
  · exact (abs_re_le_norm _).trans (dforce_size e hn hs hc hv i)
  · exact (abs_im_le_norm _).trans (dforce_size e hn hs hc hv i)
  · change |-(chord (points v) (e k) * conj (chord (points c) (e k))).re / 2| ≤ _
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (div_le_div_of_nonneg_right (abs_re_le_norm _) (by norm_num)).trans ?_
    rw [norm_mul, norm_conj]
    have h₁ := (chord_size v (e k)).trans (show 4 * ‖v‖ ≤ 4 by linarith)
    have h₂ := (chord_size c (e k)).trans (show 4 * ‖c‖ ≤ 4000 by linarith)
    linarith only [mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)]
  · change |gaugeRow (regular n) (points v) k| ≤ _
    rw [gaugeRow, abs_neg, ← re_sum]
    refine (abs_re_le_norm _).trans ((sum_bound (r := 2) ?_).trans ?_)
    · intro t
      rw [norm_mul, norm_conj, frame_size, mul_one]
      exact (norm_points_le v t).trans (by linarith)
    · have hn' : (n:ℝ) ≤ 126 := by exact_mod_cast hn
      linarith

end Erdos1045.Stationary
