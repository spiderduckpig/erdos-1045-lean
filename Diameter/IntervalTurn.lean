module

public import Diameter.Defs
public import Diameter.IntervalLog
public import Diameter.IntervalPi
public import Diameter.ConeEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Diameter.BuildAfterSaturationHessian

@[expose] public section

namespace Erdos1045.GridAngle

open Real Cone

/-- Values outside the sublevel set of the edge entropy exclude the whole
ray from one beyond them. -/
theorem phi_ray {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 0 ≤ (x - y) * (y - 1)) :
    phi y ≤ phi x := by
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hl
  have hv : x / y - 1 ≤ x - y := by
    rw [sub_le_iff_le_add, div_le_iff₀ hy]
    nlinarith only [h]
  unfold phi
  linarith only [hl, hv]

/-- A dyadic lower and upper edge ratio and decimal bounds on the two
turns at a matched pair. -/
structure Row where
  D : ℚ
  U : ℚ
  low : ℚ
  high : ℚ
  tau : ℚ
  delta : ℚ

def stepBox (n : ℕ) : QI := (QI.pi.scale (1 / (n : ℚ))).round (10^25)

theorem step_holds (n : ℕ) : (stepBox n).Holds (π / n) := by
  have h := ((QI.holds_pi.scale (1 / (n : ℚ))).round (10^25) (by decide))
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div (n : ℝ), inv_mul_eq_div] at h
  exact h

def sinStep (n : ℕ) : QI := (stepBox n).sin 20

def outside (u q : ℚ) : Prop :=
  0 < q ∧ u < q - 1 - ((QI.point q).log 30).hi

instance (u q : ℚ) : Decidable (outside u q) := by unfold outside; infer_instance

theorem outside_sound {u q : ℚ} (h : outside u q) :
    0 < (q : ℝ) ∧ (u : ℝ) < phi (q : ℝ) := by
  have hl := ((QI.holds_point q).log 30 h.1).2
  have ht := (Rat.cast_lt (K := ℝ)).mpr h.2
  rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_one] at ht
  exact ⟨Rat.cast_pos.mpr h.1, ht.trans_le (sub_le_sub_left hl _)⟩

def halfTurn (n : ℕ) (d : ℚ) : QI :=
  ((stepBox n + QI.point d).scale (1 / 2)).sin 20

theorem halfTurn_holds (n : ℕ) (d : ℚ) :
    (halfTurn n d).Holds (sin ((π / n + d) / 2)) := by
  have h := (((step_holds n).add (QI.holds_point d)).scale (1 / 2)).sin 20
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div (2 : ℝ), inv_mul_eq_div] at h
  exact h

namespace Row

def Check (a : Row) (n : ℕ) : Prop :=
  2/100 ≤ a.tau ∧ 0 ≤ a.delta ∧ a.tau + a.delta < 3/10 ∧
  (stepBox n).hi + a.delta < 4/10 ∧
  a.low ≤ 1 ∧ 1 ≤ a.high ∧ outside a.U a.low ∧ outside a.U a.high ∧
  ((QI.point a.tau).cos 20).hi ≤ 1 - a.D / (2 * (n : ℚ)) ∧
  (halfTurn n (-a.delta)).hi ≤ ((sinStep n).scale (a.low/2)).lo ∧
  ((sinStep n).scale (a.high/2)).hi ≤ (halfTurn n a.delta).lo

instance (a : Row) (n : ℕ) : Decidable (a.Check n) := by unfold Check; infer_instance

structure Bounds (a : Row) (n : ℕ) : Prop where
  tau : (0.02 : ℝ) ≤ a.tau
  delta : (0 : ℝ) ≤ a.delta
  sum : (a.tau : ℝ) + a.delta < 0.3
  step : π / n + (a.delta : ℝ) < 0.4
  low : (a.low : ℝ) ≤ 1
  high : 1 ≤ (a.high : ℝ)
  left : 0 < (a.low : ℝ) ∧ (a.U : ℝ) < phi (a.low : ℝ)
  right : 0 < (a.high : ℝ) ∧ (a.U : ℝ) < phi (a.high : ℝ)
  match_cos : cos (a.tau : ℝ) ≤ 1 - (a.D : ℝ) / (2 * n)
  sin_lower : sin ((π / n - (a.delta : ℝ)) / 2) ≤ (a.low : ℝ) / 2 * sin (π / n)
  sin_upper : (a.high : ℝ) / 2 * sin (π / n) ≤ sin ((π / n + (a.delta : ℝ)) / 2)

variable {a : Row} {n : ℕ}

theorem Check.sound (h : a.Check n) : a.Bounds n := by
  obtain ⟨ht, hd, hs, hw, hl, hu, hl', hu', hc, h₁, h₂⟩ := h
  refine ⟨?_, Rat.cast_nonneg.mpr hd, ?_, ?_, ?_, ?_, outside_sound hl',
    outside_sound hu', ?_, ?_, ?_⟩
  · have h := (Rat.cast_le (K := ℝ)).mpr ht
    norm_num at h ⊢
    exact h
  · have h := (Rat.cast_lt (K := ℝ)).mpr hs
    norm_num at h ⊢
    exact h
  · have h := (Rat.cast_lt (K := ℝ)).mpr hw
    rw [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
    linarith only [h, (step_holds n).2]
  · exact_mod_cast hl
  · exact_mod_cast hu
  · have h := (((QI.holds_point a.tau).cos 20).2).trans (Rat.cast_le.mpr hc)
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast] using h
  · have h := (halfTurn_holds n (-a.delta)).le_of_hi_le_lo
      (((step_holds n).sin 20).scale (a.low/2)) h₁
    simpa only [Rat.cast_neg, ← sub_eq_add_neg, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := (((step_holds n).sin 20).scale (a.high/2)).le_of_hi_le_lo
      (halfTurn_holds n a.delta) h₂
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem Bounds.ratios (h : a.Bounds n) {x : ℝ} (hx : 0 < x)
    (hu : phi x ≤ (a.U : ℝ)) : (a.low : ℝ) < x ∧ x < (a.high : ℝ) := by
  constructor
  · by_contra! he
    exact (h.left.2.trans_le (phi_ray hx h.left.1
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr h.low)))).not_ge hu
  · by_contra! he
    exact (h.right.2.trans_le (phi_ray hx h.right.1
      (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h.high)))).not_ge hu

theorem Bounds.match (h : a.Bounds n) (hn : 0 < n) {x : ℝ}
    (hd : 2 * n * (1 - x) ≤ (a.D : ℝ)) : cos (a.tau : ℝ) ≤ x := by
  have hp : 0 < 2 * (n : ℝ) := by positivity
  exact h.match_cos.trans (sub_le_comm.mpr ((le_div_iff₀ hp).mpr (by rwa [mul_comm])))

theorem Bounds.turn (h : a.Bounds n) {x : ℝ} (hx : 0 < x)
    (hu : phi x ≤ (a.U : ℝ)) :
    |2 * arcsin (sin (π / n) * x / 2) - π / n| ≤ (a.delta : ℝ) := by
  have ⟨hl, hr⟩ := h.ratios hx hu
  have hv : 0 ≤ π / n := by positivity
  have hp : 0 ≤ sin (π / n) := sin_nonneg_of_nonneg_of_le_pi hv
    (by linarith only [h.step, h.delta, pi_gt_three])
  have h₁ : sin ((π / n - (a.delta : ℝ)) / 2) ≤ sin (π / n) * x / 2 := by
    linarith only [h.sin_lower, mul_le_mul_of_nonneg_right hl.le hp]
  have h₂ : sin (π / n) * x / 2 ≤ sin ((π / n + (a.delta : ℝ)) / 2) := by
    linarith only [h.sin_upper, mul_le_mul_of_nonneg_right hr.le hp]
  have h₃ := arcsin_le_arcsin h₁
  have h₄ := arcsin_le_arcsin h₂
  rw [arcsin_sin (by linarith only [h.step, hv, pi_gt_three])
    (by linarith only [h.step, h.delta, pi_gt_three])] at h₃
  rw [arcsin_sin (by linarith only [h.delta, hv, pi_gt_three])
    (by linarith only [h.step, pi_gt_three])] at h₄
  exact abs_le.mpr ⟨by linarith only [h₃], by linarith only [h₄]⟩

end Row

end Erdos1045.GridAngle
