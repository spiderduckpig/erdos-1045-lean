module

public import Diameter.Defs
public import Diameter.IntervalAngles
public import Diameter.SecantLocalization
public import Diameter.Convex
import Diameter.BuildAfterEvenFixedSmooth

@[expose] public section

noncomputable section

namespace Erdos1045.GridAngle

open Real Secant Cone
open scoped ComplexConjugate

theorem unit_turn {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : 0 ≤ (y * conj x).im) :
    2 * arcsin (‖y - x‖ / 2) = (y * conj x).arg := by
  let w := y * conj x
  have hw : ‖w‖ = 1 := by unfold w; rw [norm_mul, Complex.norm_conj, hx, hy, one_mul]
  have ha : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hs
  have hb := Complex.arg_le_pi w
  have hc : cos w.arg = w.re := by simpa only [hw, one_mul] using Complex.norm_mul_cos_arg w
  have ht := cos_two_mul_eq_one_sub (w.arg / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, hc] at ht
  have he : ‖y - x‖ ^ 2 = 2 - 2 * w.re := by
    have hx' : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    have hy' : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
    simp only [w, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im] at hx' hy' ⊢
    linarith only [hx', hy']
  have hs' : 0 ≤ sin (w.arg / 2) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith only [hb, pi_pos])
  have he' : ‖y - x‖ / 2 = sin (w.arg / 2) := by
    apply (sq_eq_sq₀ (by positivity) hs').mp
    linarith only [ht, he]
  rw [he', arcsin_sin (by linarith only [ha, pi_pos]) (by linarith only [hb]),
    mul_div_cancel₀ _ two_ne_zero]

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}
  {a : Row} {x y : ℂ}

theorem angle_eq (m : ℕ) : π / ((2*m : ℕ) : ℝ) = step m := by
  rw [step, Nat.cast_mul, Nat.cast_ofNat]

theorem step_sin_pos (m : ℕ) [NeZero m] : 0 < sin (Secant.step m) :=
  sin_pos_of_pos_of_lt_pi (step_pos m) ((step_le m).trans_lt (by linarith only [pi_pos]))

def edgeRatio (z : Fin (2*m) → ℂ) (j : Fin (2*m)) : ℝ :=
  ‖z (j+1) - z j‖ / (2 * sin (Secant.step m))

/-- The actual oriented turn spans half the length of one boundary edge. -/
def EdgeTurn (z : Fin (2*m) → ℂ) (x y : ℂ) : Prop :=
  0 ≤ (y * conj x).im ∧ ∃ j : Fin (2*m), ‖y - x‖ = ‖z (j+1) - z j‖ / 2

theorem Row.Bounds.turn_cos (h : a.Bounds (2*m)) (ht : EdgeTurn z x y)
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

def transverseAxis (s : Fin (2*m) → Bool) (z : Fin (2*m) → ℂ) (j : Fin (2*m)) : ℂ :=
  let e := Word.crossing s j
  (z e.1 - z e.2) / 2

open Fin.NatCast in
theorem edge_orient (hm : 1 < m) (ho : BoundaryOrder z) (j : Fin (2*m)) :
    0 < orient (z j) (z (j+1)) (z (j+Word.half m)) ∧
    0 < orient (z j) (z (j+1)) (z (j+Word.half m+1)) := by
  have hh : ((m : ℕ) : Fin (2*m)) = Word.half m := by
    apply Fin.ext
    rw [Fin.val_cast_of_lt (by omega), Word.val_half]
  constructor
  · simpa only [Nat.cast_one, hh] using ho.cyclic j (a := 1) (b := m)
      (by omega) (by omega) (by omega)
  · simpa only [Nat.cast_add, Nat.cast_one, hh, ← add_assoc] using
      ho.cyclic j (a := 1) (b := m+1) (by omega) (by omega) (by omega)

theorem turns (hm : 1 < m) (ho : BoundaryOrder z) (s : Fin (2*m) → Bool)
    (j : Fin (2*m)) :
    EdgeTurn z (diameter z j) (transverseAxis s z j) ∧
    EdgeTurn z (transverseAxis s z j) (diameter z (j+1)) := by
  obtain ⟨h₁, h₂⟩ := edge_orient hm ho j
  obtain ⟨h₃, h₄⟩ := edge_orient hm ho (j + Word.half m)
  rw [Word.add_half_twice] at h₃ h₄
  have he : j + 1 + Word.half m = j + Word.half m + 1 := by abel
  cases hv : s j
  · simp only [EdgeTurn, diameter, transverseAxis, Word.crossing, hv, Bool.false_eq_true,
      ite_false, he]
    refine ⟨⟨?_, j + Word.half m, ?_⟩, ⟨?_, j, ?_⟩⟩
    · simp only [orient, planeDet, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im] at h₃ ⊢
      linarith only [h₃]
    · rw [← sub_div, sub_sub_sub_cancel_left, norm_div, norm_sub_rev]
      norm_num
    · simp only [orient, planeDet, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im] at h₂ ⊢
      linarith only [h₂]
    · rw [← sub_div, sub_sub_sub_cancel_right, norm_div]
      norm_num
  · simp only [EdgeTurn, diameter, transverseAxis, Word.crossing, hv, ite_true, he]
    refine ⟨⟨?_, j, ?_⟩, ⟨?_, j + Word.half m, ?_⟩⟩
    · simp only [orient, planeDet, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im] at h₁ ⊢
      linarith only [h₁]
    · rw [← sub_div, sub_sub_sub_cancel_right, norm_div]
      norm_num
    · simp only [orient, planeDet, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im] at h₄ ⊢
      linarith only [h₄]
    · rw [← sub_div, sub_sub_sub_cancel_left, norm_div, norm_sub_rev]
      norm_num

end Erdos1045.GridAngle
