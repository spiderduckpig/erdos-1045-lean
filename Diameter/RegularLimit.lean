module

public import Diameter.Defs
public import Diameter.RegularBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymptotic size of the odd regular polygon

At angle π/(2n), the log of the normalized product lies strictly between
(π²/8)(1−1/n) and π²/8. These inequalities also give an unconditional lower
bound on the normalized maximum at odd orders.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Filter Topology
open scoped Real

variable {n : ℕ}

/-- A two-sided quadratic estimate for the logarithmic loss under projection. -/
theorem regular_log_cos_bounds {x : ℝ} (hx : 0 < x) (hx' : x < π / 2) :
    x ^ 2 / 2 < -Real.log (Real.cos x) ∧
      -Real.log (Real.cos x) < (x ^ 2 / 2) / Real.cos x := by
  have hc {t : ℝ} (ht : t ∈ Set.Ico 0 (π / 2)) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le ht.1, ht.2⟩
  constructor
  · let f (t : ℝ) := -Real.log (Real.cos t) - t ^ 2 / 2
    have hd (t : ℝ) (ht : t ∈ Set.Ico 0 (π / 2)) :
        HasDerivAt f (Real.tan t - t) t := by
      have h := (((Real.hasDerivAt_cos t).log (hc ht).ne').neg).sub
        (((hasDerivAt_id' t).fun_pow 2).div_const 2)
      convert h using 1
      rw [Real.tan_eq_sin_div_cos, neg_div]
      norm_num
    have hm : StrictMonoOn f (Set.Ico 0 (π / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [(hd t (interior_subset ht)).deriv, sub_pos]
        rw [interior_Ico] at ht
        exact Real.lt_tan ht.1 ht.2
    have h := hm (show (0 : ℝ) ∈ Set.Ico 0 (π / 2) from ⟨le_rfl, Real.pi_div_two_pos⟩)
      ⟨hx.le, hx'⟩ hx
    simpa [f, sub_pos] using h
  · have hcos := hc (show x ∈ Set.Ico 0 (π / 2) from ⟨hx.le, hx'⟩)
    calc
      _ ≤ (Real.cos x)⁻¹ - 1 := by
        linarith only [Real.one_sub_inv_le_log_of_pos hcos]
      _ = (1 - Real.cos x) / Real.cos x := by field_simp
      _ < _ := (div_lt_div_of_pos_right
        (by linarith only [Real.one_sub_sq_div_two_lt_cos hx.ne']) hcos)

/-- The logarithm of the regular-polygon factor multiplying n^n at odd order. -/
def regularLogFactor (n : ℕ) : ℝ :=
  Real.log (Real.cos (π / (2 * n))) * (-((n : ℝ) * (n - 1)))

theorem regularLogFactor_bounds (hn : 2 ≤ n) :
    π ^ 2 / 8 * (1 - 1 / (n : ℝ)) < regularLogFactor n ∧
      regularLogFactor n < π ^ 2 / 8 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  let x : ℝ := π / (2 * n)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < π / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hc : 0 < Real.cos x := regular_cos_pos hn
  have hj : 1 - 1 / (n : ℝ) ≤ Real.cos x := by
    have h := Real.one_sub_mul_le_cos hx.le hx'.le
    rwa [show 2 / π * x = 1 / (n : ℝ) by unfold x; field_simp] at h
  have ha : x ^ 2 / 2 * ((n : ℝ) * (n - 1)) = π ^ 2 / 8 * (1 - 1 / (n : ℝ)) := by
    unfold x
    field_simp
    ring
  have hw : 0 < (n : ℝ) * (n - 1) := mul_pos hp (by linarith)
  obtain ⟨hl, hu⟩ := regular_log_cos_bounds hx hx'
  rw [regularLogFactor, mul_neg, ← neg_mul]
  constructor
  · rw [← ha]
    exact mul_lt_mul_of_pos_right hl hw
  · refine (mul_lt_mul_of_pos_right hu hw).trans_le ?_
    rw [div_mul_eq_mul_div, ha, div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hj (by positivity)

theorem tendsto_regularLogFactor :
    Tendsto regularLogFactor atTop (𝓝 (π ^ 2 / 8)) := by
  have h : Tendsto (fun n : ℕ => π ^ 2 / 8 * (1 - 1 / (n : ℝ))) atTop (𝓝 (π ^ 2 / 8)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat).const_mul (π ^ 2 / 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · exact (eventually_ge_atTop 2).mono fun _ hn => (regularLogFactor_bounds hn).1.le
  · exact (eventually_ge_atTop 2).mono fun _ hn => (regularLogFactor_bounds hn).2.le

theorem tendsto_regularFactor :
    Tendsto (fun n : ℕ => Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))))
      atTop (𝓝 (Real.exp (π ^ 2 / 8))) := by
  apply tendsto_regularLogFactor.rexp.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.rpow_def_of_pos (regular_cos_pos hn)]
  rfl

theorem tendsto_oddRegular :
    Tendsto (fun k : ℕ => Δ (oddRegular (2 * k + 1)) /
      ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1)) atTop (𝓝 (Real.exp (π ^ 2 / 8))) := by
  have hs : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  apply (tendsto_regularFactor.comp hs).congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Δ_oddRegular (n := 2 * k + 1) (by omega), mul_div_cancel_right₀ _ (by positivity)]
  rfl

/-- An unconditional asymptotic lower bound, requiring no conjectural upper bound. -/
theorem eventually_lt_odd_normalized_M {a : ℝ} (ha : a < Real.exp (π ^ 2 / 8)) :
    ∀ᶠ k : ℕ in atTop, a < M (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1) := by
  filter_upwards [tendsto_oddRegular.eventually (lt_mem_nhds ha), eventually_ge_atTop 1] with k hk hk'
  have h := oddRegular_feasible (n := 2 * k + 1) (by omega) ⟨k, rfl⟩
  exact lt_of_lt_of_le hk (div_le_div_of_nonneg_right (Δ_le_M h) (by positivity))

/-- The odd value statement implies its limiting form. -/
theorem odd_limit_of_odd
    (h : ∀ n : ℕ, 3 ≤ n → Odd n →
      M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n) :
    Tendsto (fun k : ℕ => M (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1)) atTop
      (𝓝 (Real.exp (π ^ 2 / 8))) := by
  apply tendsto_oddRegular.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [h (2 * k + 1) (by omega) ⟨k, rfl⟩, Δ_oddRegular (by omega)]

end Erdos1045
