module

public import Diameter.Defs
public import Diameter.IntervalRotations
public import Diameter.WordLowData
import Diameter.BuildAfterStationaryValue42

/-! # Edge and rotation bounds at orders twelve and fourteen

The turn bounds for larger orders use a sum below three tenths.
For twelve points the sum can reach 0.301. A common upper bound of
one half suffices for the trigonometric branch conditions here.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word.Low

open Real Cone GridAngle Secant Finset
open scoped ComplexConjugate Fin.NatCast

def Check (a : Row) (n : ℕ) : Prop :=
  2/100 ≤ a.tau ∧ 0 ≤ a.delta ∧ a.tau + a.delta < 5/10 ∧
  (stepBox n).hi + a.delta < 5/10 ∧
  a.low ≤ 1 ∧ 1 ≤ a.high ∧ outside a.U a.low ∧ outside a.U a.high ∧
  ((QI.point a.tau).cos 20).hi ≤ 1 - a.D / (2 * (n : ℚ)) ∧
  (halfTurn n (-a.delta)).hi ≤ ((sinStep n).scale (a.low/2)).lo ∧
  ((sinStep n).scale (a.high/2)).hi ≤ (halfTurn n a.delta).lo

instance (a : Row) (n : ℕ) : Decidable (Check a n) := by unfold Check; infer_instance

structure Bounds (a : Row) (n : ℕ) : Prop where
  tau : (0.02 : ℝ) ≤ a.tau
  delta : (0 : ℝ) ≤ a.delta
  sum : (a.tau : ℝ) + a.delta < 0.5
  step : π / n + (a.delta : ℝ) < 0.5
  low : (a.low : ℝ) ≤ 1
  high : 1 ≤ (a.high : ℝ)
  left : 0 < (a.low : ℝ) ∧ (a.U : ℝ) < phi (a.low : ℝ)
  right : 0 < (a.high : ℝ) ∧ (a.U : ℝ) < phi (a.high : ℝ)
  match_cos : cos (a.tau : ℝ) ≤ 1 - (a.D : ℝ) / (2 * n)
  sin_lower : sin ((π / n - (a.delta : ℝ)) / 2) ≤ (a.low : ℝ) / 2 * sin (π / n)
  sin_upper : (a.high : ℝ) / 2 * sin (π / n) ≤ sin ((π / n + (a.delta : ℝ)) / 2)

variable {a : Row} {n : ℕ}

theorem Check.sound (h : Check a n) : Bounds a n := by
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

theorem Bounds.ratios (h : Bounds a n) {x : ℝ} (hx : 0 < x)
    (hu : phi x ≤ (a.U : ℝ)) : (a.low : ℝ) < x ∧ x < (a.high : ℝ) := by
  constructor
  · by_contra! he
    exact (h.left.2.trans_le (phi_ray hx h.left.1
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr h.low)))).not_ge hu
  · by_contra! he
    exact (h.right.2.trans_le (phi_ray hx h.right.1
      (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h.high)))).not_ge hu

theorem Bounds.match (h : Bounds a n) (hn : 0 < n) {x : ℝ}
    (hd : 2 * n * (1 - x) ≤ (a.D : ℝ)) : cos (a.tau : ℝ) ≤ x := by
  have hp : 0 < 2 * (n : ℝ) := by positivity
  exact h.match_cos.trans (sub_le_comm.mpr ((le_div_iff₀ hp).mpr (by rwa [mul_comm])))

theorem Bounds.turn (h : Bounds a n) {x : ℝ} (hx : 0 < x)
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


theorem bounds (hn : n = 12 ∨ n = 14) : Bounds (row n) n := by
  apply Check.sound
  rcases hn with rfl | rfl <;> decide +kernel

def margin (n : ℕ) : ℚ := angle n 1 - (row n).tau

def EndCheck (n : ℕ) : Prop :=
  (row n).delta ≤ (stepBox n).lo ∧
  0 ≤ margin n ∧ margin n ≤ (stepBox n).lo ∧
  ((stepBox n - QI.point (margin n)).sin 20).hi ≤
    ((sinStep n).scale ((row n).low/2)).lo

instance (n : ℕ) : Decidable (EndCheck n) := by unfold EndCheck; infer_instance

theorem endCheck (hn : n = 12 ∨ n = 14) : EndCheck n := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem edge_cap (hn : n = 12 ∨ n = 14)
    {x : ℝ} (hx : 0 < x) (hU : phi x ≤ ((row n).U : ℝ)) :
    |arcsin (sin (π / n) * x / 2) - π / n| + ((row n).tau : ℝ) ≤
      (angle n 1 : ℝ) := by
  obtain ⟨hd, hb, hb', ht⟩ := endCheck hn
  have h := bounds hn
  have ha := step_holds n
  have hd' := (Rat.cast_le.mpr hd).trans ha.1
  have hm := (Rat.cast_le.mpr hb').trans ha.1
  have hn' := (Rat.cast_nonneg (K := ℝ)).mpr hb
  have h₁ := ((ha.sub (QI.holds_point (margin n))).sin 20).le_of_hi_le_lo
    ((ha.sin 20).scale ((row n).low/2)) ht
  rw [Rat.cast_div, Rat.cast_ofNat] at h₁
  have hp : 0 ≤ sin (π / n) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith only [h.step, h.delta, pi_gt_three])
  have h₂ : sin (π / n - (margin n : ℝ)) ≤ sin (π / n)*x/2 := by
    linarith only [h₁, mul_le_mul_of_nonneg_right (h.ratios hx hU).1.le hp]
  have h₃ := arcsin_le_arcsin h₂
  rw [arcsin_sin (by linarith only [hm, pi_pos])
    (by linarith only [hn', h.step, h.delta, pi_gt_three])] at h₃
  have ht' := (abs_le.mp (h.turn hx hU)).2
  have h₄ : |arcsin (sin (π / n) * x / 2) - π / n| ≤ (margin n : ℝ) :=
    abs_le.mpr ⟨by linarith only [h₃], by linarith only [ht', hd', hn']⟩
  rw [margin, Rat.cast_sub] at h₄
  exact le_sub_iff_add_le.mp h₄


variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ} {x y : ℂ}

theorem Bounds.turn_cos (h : Bounds a (2*m)) (ht : EdgeTurn z x y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ∀ j, 0 < edgeRatio z j ∧ phi (edgeRatio z j) ≤ (a.U : ℝ)) :
    cos (a.delta : ℝ) ≤
      ((y * conj x) * ((cos (Secant.step m) : ℂ) - sin (Secant.step m) * Complex.I)).re := by
  obtain ⟨hs, j, hj⟩ := ht
  have hw : ‖y * conj x‖ = 1 := by rw [norm_mul, Complex.norm_conj, hx, hy, one_mul]
  have hv := h.turn (he j).1 (he j).2
  rw [angle_eq] at hv
  have hd : sin (Secant.step m) * edgeRatio z j = ‖y - x‖ := by
    rw [hj, edgeRatio]
    have hp := (step_sin_pos m).ne'
    field_simp
  rw [hd, unit_turn hx hy hs] at hv
  have hu := cos_lower (by linarith only [h.tau, h.sum, pi_gt_three] :
    (a.delta : ℝ) < π/2) hv
  have hc := Complex.norm_mul_cos_arg (y * conj x)
  have hs' := Complex.norm_mul_sin_arg (y * conj x)
  rw [hw, one_mul] at hc hs'
  rw [cos_sub, hc, hs'] at hu
  simpa only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero,
    sub_zero, zero_sub, mul_neg, sub_neg_eq_add] using hu

theorem bound_rotations (h : Bounds a (2*m)) (hm : 1 < m)
    (ho : BoundaryOrder z) (hi : Function.Injective z) (hc : Secant.Contacts z (Word.endpoints s))
    (hd : alignment z grid ≤ (a.D : ℝ)) (hu : Perimeter.V z 1 1 ≤ (a.U : ℝ)) :
    Rotations s grid mid z a.tau a.delta := by
  have he := edges_of_entropy hi hu
  refine ⟨by linarith only [h.tau], h.delta, by linarith only [h.sum, pi_gt_three], ?_, ?_, ?_⟩
  · intro i
    apply h.match (by omega)
    rw [alignment_matches] at hd
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hd
    exact single_le_sum (f := fun j ↦ 1 - (matched grid z j).re)
      (fun j _ ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq
        ((grid_frame m).norm_matched hc j))) (mem_univ i)
  · intro i
    rw [left_re]
    exact h.turn_cos (turns hm ho s (slot i)).1 (norm_diameter hc i).1
      (norm_transverseAxis hc i) he
  · intro i
    rw [right_re]
    exact h.turn_cos (turns hm ho s (slot i)).2 (norm_transverseAxis hc i)
      (norm_diameter hc i).2 he

end Erdos1045.Word.Low
