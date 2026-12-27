module

public import Diameter.Defs
public import Diameter.FrozenDeviation
public import Diameter.TailSupport

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Tail (mean)

variable {m : ℕ} [NeZero m] {a : State} {r : Row} {f : Fields (2 * m)}

structure ScoreData (a : State) (f : Fields (2 * m)) : Prop where
  best : ∀ t : Fin (2 * m) → Bool, Word.Anti t → Box.score t ≤ a.B
  model : a.V = Box.V f.q
  loss : a.d = a.n ^ 2 * (a.B - Box.score f.word)

theorem scaled_linear {x n M : ℝ} (hx : 0 ≤ x) (hn : 0 < n)
    (hM : 0 ≤ M) (hMn : M ≤ n) : M ^ 2 * (x / n) ≤ M * x := by
  rw [← mul_div_assoc, div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hMn (mul_nonneg hM hx)]

namespace FieldData

theorem compare_unsigned (h : FieldData a f) (ha : Spectral a) (hs : ScoreData a f)
    (hr : r.Valid) (hb : Ready a r) (hq : a.Q ≤ r.q) (hu : r.useWord = false) :
    r.alpha * a.d ≤ (r.scale a.n) ^ 2 * (a.B - a.V) +
      r.error (r.scale a.n * a.S) (r.scale a.n * a.W) := by
  have hq₂ := h.radial.le.trans (pow_le_pow_left₀ ha.radial₀ hq 2)
  have h₁ := Tail.support_upper (h.order_ge ha) hs.best f.q f.θ (f.E r) hr.q₀ hq₂
    ha.angle₀ h.angle (error₀ hr f) (h.unsigned_error ha hr hb)
  rw [← hs.model, ← h.order] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (r.scale a.n))
  have hm := (ha.scale_pos r).le
  have hm' := (r.scale_range ha.order).2.2
  have h₃ := mul_le_mul_of_nonneg_left (h.mean_error ha hr hb hm hm')
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.63) hr.q₀)
  have hp := hr.q₀
  have hS := ha.angle₀
  have h₄ := scaled_linear (by positivity : 0 ≤ 6.29 * 0.355 * r.q * a.S) ha.pos hm hm'
  unfold Row.cost at h₃
  simp only [Row.alpha, Row.error, Row.slope, Row.G, hu, Bool.false_eq_true, ite_false]
  linarith only [h₂, h₃, h₄]

theorem compare_signed (h : FieldData a f) (ha : Spectral a) (hs : ScoreData a f)
    (hr : r.Valid) (hb : Ready a r) (hq : a.Q ≤ r.q) (hu : r.useWord = true) :
    r.alpha * a.d ≤ (r.scale a.n) ^ 2 * (a.B - a.V) +
      r.error (r.scale a.n * a.S) (r.scale a.n * a.W) := by
  have h₁ := Tail.signed_upper (h.order_ge ha) hs.best f.word f.q f.θ (f.signedE r)
    ha.angle₀ h.angle hr.s₀ (fun i => (abs_le.mp (h.w_le hb i)).1) (h.signed_error ha hr hb)
    r.box.sharp ha.best (fun hsh => by rw [← h.order, ← hs.loss]; exact hb.loss hsh)
  rw [← hs.model, ← h.order] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg a.n)
  have h₃ := h.mean_signed ha hr hb hq
  have h₄ := h.diff_sq ha hr hb hu hq
  have h₅ : a.n ^ 2 * ((if r.box.sharp then 2.46 else 2.80) * a.S / a.n) =
      (if r.box.sharp then 2.46 else 2.80) * (a.n * a.S) := by
    have hn := ha.pos
    field_simp
  unfold Row.costSigned Row.cost at h₃
  unfold Row.rms at h₄
  simp only [Row.alpha, Row.error, Row.slope, Row.G, Row.scale, hu, hr.after hu,
    Bool.false_eq_true, ite_false, ite_true, hs.loss]
  linarith only [h₂, h₃, h₄, h₅]

theorem compare (h : FieldData a f) (ha : Spectral a) (hs : ScoreData a f)
    (hr : r.Valid) (hb : Ready a r) (hq : a.Q ≤ r.q) :
    r.alpha * a.d ≤ (r.scale a.n) ^ 2 * (a.B - a.V) +
      r.error (r.scale a.n * a.S) (r.scale a.n * a.W) := by
  cases hu : r.useWord with
  | true => exact h.compare_signed ha hs hr hb hq hu
  | false => exact h.compare_unsigned ha hs hr hb hq hu

end FieldData

end Erdos1045.Frozen
