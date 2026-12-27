module

public import Diameter.Defs
public import Diameter.FrozenAngular

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real

/-- Scalar consequences of the spectral bounds and the trial word. -/
structure Spectral (a : State) : Prop where
  order : 128 ≤ a.n
  angle₀ : 0 ≤ a.S
  free₀ : 0 ≤ a.W
  radial₀ : 0 ≤ a.Q
  first₀ : 0 ≤ a.P
  value₀ : 0 ≤ a.V
  loss₀ : 0 ≤ a.d
  best : 0.256 ≤ a.B
  spectral : a.V ≤ 0.251 / 2 * (a.Q ^ 2 - a.P ^ 2)

variable {a : State} {r : Row} {ι : Type*} [Fintype ι] {f : Frame ι} {D τ : ℝ}

/-- Norm estimates on the three summands of the chord, prior to taking logarithms. -/
structure ChordData (a : State) (f : Frame ι) (D τ : ℝ) : Prop where
  angle₀ : 0 ≤ τ
  angle : a.n * τ ≤ 4.32 * kappa a.n * a.S
  deficit₀ : 0 ≤ D
  deficit : D ≤ 0.509 * a.S ^ 2
  linear : f.linear ≤ -(1 - 1 / 128) * (1 - τ ^ 2 / 12) * D
  real : √(Real.cos τ ^ 2 * a.S ^ 2 - D / 2) - τ * √D / 2 ≤ √(realSq f.Z)
  imag : √(imagSq f.Z) ≤ √(D / 2) + τ * a.S
  size : sizeSq f.Z ≤ ((1 + 1.4 * τ) * a.S) ^ 2
  peak : ∀ i, ‖f.Z i‖ ≤ 0.64 * a.S + τ
  free : realSq f.U = a.W ^ 2 + imagSq f.U
  freeImag : imagSq f.U ≤ 0.26 * a.W ^ 2
  freePeak : ∀ i, ‖f.U i‖ ≤ 0.653 * a.W
  model : f.model = a.V
  mass : sizeSq f.X ≤ 1.52 * a.V + a.P ^ 2 / 2
  orthogonal : f.cross = 0
  distinct : ∀ i, 1 + f.X i + (f.Z i + f.U i) ≠ 0
  radius : ∀ i, ‖1 + f.X i + (f.Z i + f.U i)‖ ≤ 1.8
  sector : ∀ i, |(1 + f.X i + (f.Z i + f.U i)).arg| ≤ 0.27
  trial : a.B - 0.9 / a.n ^ 2 ≤ f.objective

theorem Spectral.pos (ha : Spectral a) : 0 < a.n := by linarith only [ha.order]

theorem Spectral.scale_ge (ha : Spectral a) (r : Row) : 128 ≤ r.scale a.n :=
  (r.scale_range ha.order).1.trans (r.scale_range ha.order).2.1

theorem Spectral.scale_pos (ha : Spectral a) (r : Row) : 0 < r.scale a.n := by
  linarith only [ha.scale_ge r]

theorem ChordData.angle_bound (h : ChordData a f D τ) (ha : Spectral a) (hb : Ready a r) :
    τ ≤ r.t := by
  have hk := kappa_scale ha.order
  have h₁ := mul_le_mul_of_nonneg_right hk ha.angle₀
  have h₂ := mul_le_mul_of_nonneg_left hb.angle ha.pos.le
  apply le_of_mul_le_mul_left _ ha.pos
  unfold Row.t
  linarith only [h₁, h₂, h.angle]

theorem ChordData.fits (h : ChordData a f D τ) (ha : Spectral a)
    (hr : r.Valid) (hb : Ready a r) (hx : ∀ i, ‖f.X i‖ ≤ r.X / r.scale a.n) :
    f.Fits r := by
  have hX : 0 ≤ r.X := by have := hr.x₀; unfold Row.x at this; linarith
  intro i
  refine ⟨(hx i).trans (div_le_div_of_nonneg_left hX (by norm_num) (ha.scale_ge r)),
    ?_, h.distinct i, h.radius i, h.sector i⟩
  apply (norm_add_le _ _).trans
  unfold Row.rad
  linarith only [h.peak i, h.freePeak i, hb.angle, hb.free, h.angle_bound ha hb]

theorem ChordData.fourth_bound (h : ChordData a f D τ) (ha : Spectral a)
    (hr : r.Valid) (hb : Ready a r) (hq : a.Q ≤ r.q)
    (hx : ∀ i, ‖f.X i‖ ≤ r.X / r.scale a.n) :
    fourth f.X ≤ (r.F / r.scale a.n) ^ 2 := by
  apply Frozen.fourth_bound hx (le_refl (sizeSq f.X))
  rw [div_pow, div_pow, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hQ := pow_le_pow_left₀ ha.radial₀ hq 2
  rcases hr.mass with hv | hp
  · apply le_trans _ hv
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold Row.massV
    linarith only [h.mass, hQ, ha.spectral, hb.energy]
  · apply le_trans _ hp
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold Row.massP
    linarith only [h.mass, hQ, ha.spectral, sq_nonneg a.P,
      pow_le_pow_left₀ ha.first₀ hb.first 2]

theorem ChordData.log_estimate (h : ChordData a f D τ) (ha : Spectral a)
    (hr : r.Valid) (hb : Ready a r) (hq : a.Q ≤ r.q)
    (hx : ∀ i, ‖f.X i‖ ≤ r.X / r.scale a.n) :
    f.objective - a.V ≤ (r.F / r.scale a.n) ^ 2 / 2 +
      2 / (1 - r.x ^ 2) * (r.F / r.scale a.n * ((1 + 1.4 * r.t) * a.S) +
        r.x * (r.F / r.scale a.n * (1.234 * a.W))) -
      r.A * a.S ^ 2 - r.B * a.W ^ 2 := by
  have hτ := h.angle₀
  have ht := h.angle_bound ha hb
  have hS := ha.angle₀
  have hW := ha.free₀
  have hF := hr.F₀
  have hM := ha.scale_pos r
  have ht' := hr.nonneg_t
  have hu : sizeSq f.U ≤ (1.234 * a.W) ^ 2 := by
    rw [sizeSq_eq, h.free]
    linarith only [h.freeImag, sq_nonneg a.W]
  have hz : sizeSq f.Z ≤ ((1 + 1.4 * r.t) * a.S) ^ 2 := h.size.trans (by gcongr)
  have he := f.estimate hr (h.fits ha hr hb hx) (h.fourth_bound ha hr hb hq hx)
    hz hu (by positivity) (by positivity) (by positivity) h.orthogonal
  have hq' := hr.coercive (a := a) hS h.deficit₀ h.deficit hτ ht
    (by unfold realSq; positivity) (by unfold imagSq; positivity) h.real h.imag
      h.linear h.free h.freeImag
  rw [h.model] at he
  linarith only [he, hq']

theorem ChordData.log_bound (h : ChordData a f D τ) (ha : Spectral a)
    (hr : r.Valid) (hb : Ready a r) (hq : a.Q ≤ r.q)
    (hx : ∀ i, ‖f.X i‖ ≤ r.X / r.scale a.n) :
    (r.scale a.n) ^ 2 * (a.B - a.V) ≤ r.upper (r.scale a.n * a.S) (r.scale a.n * a.W) := by
  have hm := ha.scale_pos r
  have hn := ha.pos
  have hx' := hr.denom
  have h₁ : a.B - a.V ≤ 0.9 / (r.scale a.n) ^ 2 + (f.objective - a.V) := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.9) (pow_pos hm 2)
      (pow_le_pow_left₀ hm.le (r.scale_range ha.order).2.2 2)
    linarith only [hh, h.trial]
  have h₂ : r.F ^ 2 / 2 ≤ r.F ^ 2 / (2 * (1 - r.x ^ 2)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith only [sq_nonneg r.x]
  apply (mul_le_mul_of_nonneg_left
    (h₁.trans (add_le_add le_rfl (h.log_estimate ha hr hb hq hx))) (sq_nonneg _)).trans
  apply le_trans _ (show r.upper (r.scale a.n * a.S) (r.scale a.n * a.W) -
      r.F ^ 2 / (2 * (1 - r.x ^ 2)) + r.F ^ 2 / 2 ≤ _ from by linarith only [h₂])
  apply le_of_eq
  unfold Row.upper form Row.P Row.Q Row.R
  field_simp
  ring

end Erdos1045.Frozen