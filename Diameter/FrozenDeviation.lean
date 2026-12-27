module

public import Diameter.Defs
public import Diameter.FrozenMeans

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Tail (mean)

variable {n : ℕ} [NeZero n] {a : State} {r : Row} {f : Fields n}

theorem Row.Valid.peak₀ (hr : r.Valid) : 0 ≤ r.peak := by
  have hX : 0 ≤ r.X := by have := hr.x₀; unfold Row.x at this; linarith
  have hp := hr.p₀
  have ht := hr.nonneg_t
  have hw := hr.w₀
  unfold Row.peak
  positivity

theorem Row.Valid.after (hr : r.Valid) (hu : r.useWord = true) : r.initial = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Bool.false_ne_true ((hr.start h).2.2.symm.trans hu)

/-- The normalized Euclidean norm obtained directly from the crossing error. -/
def Row.deviation (r : Row) (a : State) :=
  0.25 * a.S + (0.16 * (2 * r.box.s * (0.25 * a.S)) +
    0.51 * r.D * (r.t * (1.01 * (a.S / a.n))) +
    r.sec * (4.32 * kappa a.n * a.S / a.n * (r.box.p + 0.0815 * (a.n * a.W))) +
    1.58 / a.n ^ 2 * (a.n * r.peak * (r.p₂ + 0.0815 * (a.n * a.W))))

theorem Row.deviation_le (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hn : r.initial = false) : r.deviation a ≤ r.rms (a.n * a.S) (a.n * a.W) / a.n := by
  have h := ha.pos
  have hS := ha.angle₀
  have hD := hr.D₀
  have ht := hr.nonneg_t
  have hp := hr.p₀
  have hW := ha.free₀
  have hsec := hr.sec_pos
  have h₁ := mul_le_mul_of_nonneg_right ha.order (show 0 ≤ r.D * r.t * a.S by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (kappa_scale ha.order)
    (show 0 ≤ r.sec * r.box.p * a.S by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (hb.scaled hn)
    (show 0 ≤ r.sec * a.n * a.W by positivity)
  rw [le_div_iff₀ h]
  unfold deviation rms a₁ a₂ a₃
  rw [show (0.25 * a.S + (0.16 * (2 * r.box.s * (0.25 * a.S)) +
    0.51 * r.D * (r.t * (1.01 * (a.S / a.n))) +
    r.sec * (4.32 * kappa a.n * a.S / a.n * (r.box.p + 0.0815 * (a.n * a.W))) +
    1.58 / a.n ^ 2 * (a.n * r.peak * (r.p₂ + 0.0815 * (a.n * a.W))))) * a.n =
    (1 + 0.32 * r.box.s) * 0.25 * a.n * a.S +
    0.51 * r.D * r.t * 1.01 * a.S +
    4.32 * r.sec * (kappa a.n * a.S) * (r.box.p + 0.0815 * (a.n * a.W)) +
    1.58 * r.peak * (r.p₂ + 0.0815 * (a.n * a.W)) by field_simp; ring]
  linarith only [h₁, h₂, h₃]

theorem Row.rms_le (ha : Spectral a) (hr : r.Valid) (hb : Ready a r) :
    r.rms (a.n * a.S) (a.n * a.W) / a.n ≤ r.diff := by
  have hn := ha.pos
  have hs := hr.s₀
  have hp := hr.p₀
  have ht := hr.nonneg_t
  have hq := hr.q₀
  have hk := hr.peak₀
  have hD := hr.D₀
  have hc := hr.sec_pos
  have h₁ : 0 ≤ a.n * r.a₁ := by unfold a₁; positivity
  have h₂ : 0 ≤ a.n * r.a₂ := by unfold a₂; positivity
  have h₃ : 0 ≤ r.a₃ := by unfold a₃ p₂; positivity
  rw [div_le_iff₀ hn]
  unfold rms diff
  linarith only [mul_le_mul_of_nonneg_left hb.angle h₁,
    mul_le_mul_of_nonneg_left hb.free h₂, mul_le_mul_of_nonneg_right ha.order h₃]

namespace FieldData

theorem deviation (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hn : r.initial = false) (hq : a.Q ≤ r.q) :
    RMS (f.q - Box.field f.word) (r.rms (a.n * a.S) (a.n * a.W) / a.n) := by
  have h₁ := (h.omega.square (show 0 ≤ 2 * r.box.s from mul_nonneg (by norm_num) hr.s₀)
    (h.w_le hb)).smul (by norm_num : (0 : ℝ) ≤ 0.16)
  have h₂ := ((h.h_rms ha).square hr.nonneg_t (h.h_le ha hb)).smul
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.51) hr.D₀)
  have h₃ := ((h.p_rms hb).mul ((abs_nonneg _).trans (h.midMax 0)) h.midMax).abs_list.smul
    hr.sec_pos.le
  have h₄ := ((h.j_rms ha hr hb hq).square (mul_nonneg ha.pos.le hr.peak₀)
    (h.j_max ha hr hb hn)).smul (show 0 ≤ 1.58 / a.n ^ 2 by positivity)
  apply RMS.mono _ (Row.deviation_le ha hr hb hn)
  apply (h.omega.abs_list.add (((h₁.add h₂).add h₃).add h₄)).major
  intro i
  have he := h.signed_error ha hr hb i
  have hs := abs_sub_abs_le_abs_sub (f.q i - Box.field f.word i)
    ((if f.word i then 1 else -1) * f.ω i)
  rw [abs_mul, show |(if f.word i then 1 else -1 : ℝ)| = 1 by split <;> norm_num, one_mul] at hs
  unfold Fields.signedE Fields.E Row.slotError at he
  rw [← h.order] at he
  rw [Pi.sub_apply]
  exact (sub_le_iff_le_add'.mp (hs.trans he))

theorem diff_sq (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hu : r.useWord = true) (hq : a.Q ≤ r.q) :
    a.n ^ 2 * mean (fun i => (f.q i - Box.field f.word i) ^ 2) ≤
      (r.rms (a.n * a.S) (a.n * a.W)) ^ 2 := by
  have h₁ := (h.deviation ha hr hb (hr.after hu) hq).sq
  rw [div_pow, le_div_iff₀ (pow_pos ha.pos 2), mul_comm] at h₁
  exact h₁

end FieldData

end Erdos1045.Frozen
