module

public import Diameter.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Set

/-- Entropy of one length relative to its regular chord. -/
abbrev phi (r : ℝ) : ℝ := r - 1 - log r

theorem phi_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ phi r :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hr)

private def remainder (r : ℝ) := phi r - 3 * (r - 1) ^ 2 / (2 * (1 + 2 * r))

private theorem deriv_remainder {r : ℝ} (hr : 0 < r) :
    HasDerivAt remainder ((r - 1) ^ 3 / (r * (1 + 2 * r) ^ 2)) r := by
  have h₁ := (hasDerivAt_id' r).sub_const 1
  have h₂ := (((hasDerivAt_id' r).const_mul 2).const_add 1).const_mul 2
  have hp : 0 < 1 + 2 * r := by positivity
  have hq : 2 * (1 + 2 * r) ≠ 0 := by positivity
  have h₃ := ((h₁.pow 2).const_mul 3).fun_div h₂ hq
  convert (h₁.sub (Real.hasDerivAt_log hr.ne')).sub h₃ using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  ring

/-- Rational lower bound for entropy, sharp to third order at one. -/
theorem phi_lower {r : ℝ} (hr : 0 < r) :
    3 * (r - 1) ^ 2 ≤ 2 * (1 + 2 * r) * phi r := by
  have h₁ : remainder 1 = 0 := by norm_num [remainder, phi]
  have h : remainder 1 ≤ remainder r := by
    rcases le_total r 1 with hl | hl
    · have hm : AntitoneOn remainder (Icc r 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r 1) ?_
          (f' := fun x => (x - 1) ^ 3 / (x * (1 + 2 * x) ^ 2)) ?_ ?_
        · exact fun x hx => (deriv_remainder (hr.trans_le hx.1)).continuousAt.continuousWithinAt
        · exact fun x hx => (deriv_remainder (hr.trans_le (interior_subset hx).1)).hasDerivWithinAt
        · intro x hx
          have hx' : 0 < x := hr.trans_le (interior_subset hx).1
          have hx1 : x ≤ 1 := (interior_subset hx).2
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          rw [pow_succ]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hx1)
      exact hm ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
    · have hm : MonotoneOn remainder (Icc 1 r) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 r) ?_
          (f' := fun x => (x - 1) ^ 3 / (x * (1 + 2 * x) ^ 2)) ?_ ?_
        · exact fun x hx =>
            (deriv_remainder (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (deriv_remainder (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt
        · intro x hx
          have hx1 : 1 ≤ x := (interior_subset hx).1
          have hx' : 0 < x := zero_lt_one.trans_le hx1
          have hx0 : 0 ≤ x - 1 := sub_nonneg.mpr hx1
          exact div_nonneg (pow_nonneg hx0 _) (by positivity)
      exact hm ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
  rw [h₁] at h
  unfold remainder at h
  rw [mul_comm (2 * (1 + 2 * r))]
  exact (div_le_iff₀ (by positivity : 0 < 2 * (1 + 2 * r))).mp (sub_nonneg.mp h)

theorem phi_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * phi (√(x * y)) ≤ phi x + phi y := by
  have h : √(x * y) ≤ (x + y) / 2 :=
    (sqrt_le_left (by positivity : 0 ≤ (x + y) / 2)).mpr (by nlinarith [sq_nonneg (x - y)])
  unfold phi
  rw [log_sqrt (by positivity), log_mul hx.ne' hy.ne']
  linarith

theorem radius_lt_three_halves {x : ℝ} (hx : 0 < x) (hu : phi x ≤ 0.09) : x < 1.5 := by
  by_contra! h
  have h' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * (1 + 2 * x) by positivity)
  nlinarith only [h, h', phi_lower hx, sq_nonneg (x - 1.5)]

/-- Two edges spending at most 0.09 in total entropy. -/
theorem edge_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : phi x + phi y ≤ 0.09) :
    x < 1.5 ∧ y < 1.5 ∧ 0.72 ^ 2 < x * y := by
  refine ⟨radius_lt_three_halves hx (by linarith [phi_nonneg hy]),
    radius_lt_three_halves hy (by linarith [phi_nonneg hx]), ?_⟩
  have hp : 0 < √(x * y) := by positivity
  have hv : phi (√(x * y)) ≤ 0.045 := by linarith [phi_pair hx hy]
  have h : 0.72 < √(x * y) := by
    by_contra! hl
    have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * (1 + 2 * √(x * y)) by positivity)
    nlinarith only [hl, ht, phi_lower hp, sq_nonneg (√(x * y) - 0.72)]
  nlinarith only [h, sq_sqrt (mul_pos hx hy).le, sq_nonneg (√(x * y) - 0.72)]

/-- A uniform upper bound on the squared distance to one from entropy. -/
theorem sq_deviation_le {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (r - 1) ^ 2 ≤ (2 * (1 + 2 * R) / 3) * phi r := by
  nlinarith only [phi_lower hr, mul_le_mul_of_nonneg_right hR (phi_nonneg hr)]

end Erdos1045.Cone
