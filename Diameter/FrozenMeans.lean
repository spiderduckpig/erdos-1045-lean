module

public import Diameter.Defs
public import Diameter.FrozenAmplitude

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real
open Tail (mean mean_le mean_add mean_mul mean_const)

def Row.cost (r : Row) (y z : ℝ) :=
  r.theta * y ^ 2 + r.mix * y * (r.box.p + 0.0815 * z)

def Row.costSigned (r : Row) (y z : ℝ) :=
  r.cost y z + 1.58 * (r.p₂ + 0.0815 * z) ^ 2

def Row.rms (r : Row) (y z : ℝ) := r.a₁ * y + r.a₂ * z + r.a₃

variable {n : ℕ} [NeZero n] {a : State} {r : Row} {f : Fields n}

namespace FieldData

theorem mean_mixed (h : FieldData a f) (ha : Spectral a)
    (hr : r.Valid) (hb : Ready a r) {M : ℝ} (hM : 0 ≤ M) (hMn : M ≤ a.n) :
    M ^ 2 * mean (fun i => |f.h i * f.p i|) ≤
      1.01 * (M * a.S) * (r.box.p + 0.0815 * (M * a.W)) := by
  have hn := ha.pos
  have hS := ha.angle₀
  have h₁ := (h.h_rms ha).prod (h.p_rms hb)
  have h₂ : M * r.box.p / a.n ≤ r.box.p :=
    (div_le_iff₀ hn).mpr (by linarith only [mul_le_mul_of_nonneg_right hMn hr.p₀])
  apply (mul_le_mul_of_nonneg_left h₁ (sq_nonneg M)).trans
  rw [show M ^ 2 * (1.01 * (a.S / a.n) * (r.box.p + 0.0815 * (a.n * a.W))) =
    1.01 * (M * a.S) * (M * r.box.p / a.n + 0.0815 * (M * a.W)) by field_simp]
  exact mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) (by positivity)

theorem mean_error (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    {M : ℝ} (hM : 0 ≤ M) (hMn : M ≤ a.n) :
    M ^ 2 * mean (f.E r) ≤ r.cost (M * a.S) (M * a.W) := by
  have hmid : mean (fun i => f.h i ^ 2) ≤ 2 * 0.509 * (a.S / 128) ^ 2 :=
    h.mid.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ha.angle₀ ha.pos.le)
      (div_le_div_of_nonneg_left ha.angle₀ (by norm_num) ha.order) 2) (by norm_num))
  have hm := mul_le_mul_of_nonneg_left hmid (mul_nonneg (sq_nonneg M) hr.D₀)
  have hp := mul_le_mul_of_nonneg_left (h.mean_mixed ha hr hb hM hMn) hr.sec_pos.le
  have hw := mul_le_mul_of_nonneg_left h.omega.sq (sq_nonneg M)
  unfold Fields.E Row.slotError Row.cost Row.theta Row.mix
  rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul]
  linarith only [hm, hp, hw]

theorem j_rms (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hq : a.Q ≤ r.q) : RMS (f.J r) (r.p₂ + 0.0815 * (a.n * a.W)) := by
  have h₁ : RMS f.q a.Q := ⟨ha.radial₀, h.radial.le⟩
  have h₂ := (h.p_rms hb).abs_list.add ((h₁.mono hq).abs_list.smul hr.nonneg_t)
  exact h₂.mono (by unfold Row.p₂; linarith)

theorem mean_signed (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hq : a.Q ≤ r.q) :
    a.n ^ 2 * mean (f.signedE r) ≤ r.costSigned (a.n * a.S) (a.n * a.W) := by
  have h₁ := h.mean_error ha hr hb ha.pos.le le_rfl
  have h₂ := (h.j_rms ha hr hb hq).sq
  unfold Fields.signedE Row.costSigned
  rw [mean_add, mean_mul, ← h.order, mul_add, ← mul_assoc _ (1.58 / _),
    mul_div_cancel₀ _ (pow_ne_zero 2 ha.pos.ne')]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem j_max (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hn : r.initial = false) (i : Fin n) :
    |f.J r i| ≤ a.n * r.peak := by
  have ht := hr.nonneg_t
  have hp := hr.p₀
  have hQ : |f.q i| ≤ r.X := by linarith only [h.q_peak ha hr hb hn i, ha.first₀]
  have hX := (abs_nonneg _).trans hQ
  have hx : 0 ≤ 1.415 * r.box.p + r.t * r.X := by positivity
  unfold Fields.J Row.peak
  rw [abs_of_nonneg (show 0 ≤ |f.p i| + r.t * |f.q i| by positivity)]
  linarith only [h.p_peak ha hb i, mul_le_mul_of_nonneg_left hQ ht,
    mul_le_mul_of_nonneg_right ha.order hx]

end FieldData

end Erdos1045.Frozen