module

public import Diameter.Convex
public import Mathlib.Tactic.Positivity
import Diameter.BuildAfterSaturationWeights

@[expose] public section

noncomputable section

namespace Erdos1045

theorem planeDet_sq_add_planeDot_sq (x y : ℂ) :
    planeDet x y ^ 2 + planeDot x y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simp only [planeDet, planeDot, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem planeDet_sq_le (x y : ℂ) :
    planeDet x y ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← planeDet_sq_add_planeDot_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

namespace FourPoint

/-- The negative scalar product of the rays from the first point. -/
def corner (a b d : ℂ) : ℝ := -planeDot (b - a) (d - a)

private theorem projection_identity {A B D R s q u P Q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hs : 0 < s) (hq : 0 < q)
    (hD : D = A + B + 2 * q) (hS : s ^ 2 + q ^ 2 = A * B)
    (hU : 2 * s * u = q * D + (B + q) * P + (A + q) * Q)
    (hR : 4 * s ^ 2 * R =
      B * (A + P) ^ 2 + A * (B + Q) ^ 2 + 2 * q * (A + P) * (B + Q)) :
    0 < u ∧ q ^ 2 * D * R ≤ (s ^ 2 + q ^ 2) * u ^ 2 := by
  have hd : 0 < D := by rw [hD]; positivity
  have hu : 0 < 2 * s * u := by rw [hU]; positivity
  refine ⟨pos_of_mul_pos_right hu (by positivity), ?_⟩
  have hid :
      A * B * (q * D + (B + q) * P + (A + q) * Q) ^ 2 -
        q ^ 2 * D * (B * (A + P) ^ 2 + A * (B + Q) ^ 2 + 2 * q * (A + P) * (B + Q)) =
        (A * B - q ^ 2) * ((B * P + A * Q) ^ 2 +
          2 * q * (B * P ^ 2 + A * Q ^ 2 + D * (P * Q + B * P + A * Q))) := by
    rw [hD]
    ring
  rw [← hU, ← hR, ← hS, add_sub_cancel_right] at hid
  have hnn : 0 ≤ s ^ 2 * ((B * P + A * Q) ^ 2 +
          2 * q * (B * P ^ 2 + A * Q ^ 2 + D * (P * Q + B * P + A * Q))) := by
    positivity
  rw [← hid] at hnn
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * s ^ 2 by positivity)).mp
  linarith only [hnn]

private theorem slack_nonneg {x u : ℂ} (h : ‖u - x‖ ≤ ‖u‖) :
    0 ≤ 2 * planeDot x u - ‖x‖ ^ 2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [planeDot, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at he ⊢
  linarith only [he]

private theorem projection_vector {x y u : ℂ}
    (hP : ‖u - x‖ ≤ ‖u‖) (hQ : ‖u - y‖ ≤ ‖u‖)
    (hs : 0 < planeDet x y) (hq : 0 < -planeDot x y) :
    0 < -planeDet (y - x) (u - x) ∧
    (-planeDot x y) ^ 2 * ‖y - x‖ ^ 2 * ‖u‖ ^ 2 ≤
      (planeDet x y ^ 2 + (-planeDot x y) ^ 2) * (-planeDet (y - x) (u - x)) ^ 2 := by
  refine projection_identity (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)
    (slack_nonneg hP) (slack_nonneg hQ) hs hq ?_ ?_ ?_ ?_
  · simp only [planeDot, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  · rw [neg_sq, planeDet_sq_add_planeDot_sq]
  · simp only [planeDot, planeDet, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    ring
  · simp only [planeDot, planeDet, Complex.sq_norm, Complex.normSq_apply]
    ring

/-- At an obtuse vertex `a`, a diameter partner `e` must be strictly on the far
side of `bd`. Its height is at least the diameter times the absolute cosine
of the obtuse angle. -/
theorem partner_projection {a b d e : ℂ}
    (he : ‖e - a‖ = 2) (heb : ‖e - b‖ ≤ 2) (hed : ‖e - d‖ ≤ 2)
    (hs : 0 < orient a b d) (hq : 0 < corner a b d) :
    0 < -orient b d e ∧ corner a b d ^ 2 * (4 * ‖d - b‖ ^ 2) ≤
      (orient a b d ^ 2 + corner a b d ^ 2) * (-orient b d e) ^ 2 := by
  have h := projection_vector (x := b - a) (y := d - a) (u := e - a)
    (by rw [sub_sub_sub_cancel_right, he]; exact heb)
    (by rw [sub_sub_sub_cancel_right, he]; exact hed) hs hq
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, he] at h
  exact ⟨h.1, by unfold corner orient; linarith only [h.2]⟩

end FourPoint

end Erdos1045
