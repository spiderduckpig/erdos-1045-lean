module

public import Diameter.Defs
public import Diameter.FrozenFields
import Diameter.BuildAfterProjectionCone

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real
open Tail (mean mean_le mean_add mean_mul mean_const)

def majorant (A u : ℝ) := A + u + 0.16 * u ^ 2
def lossCoeff (s : ℝ) := 1 + 0.32 * 1.571 + 0.64 * s + 0.1024 * s ^ 2

theorem majorant_sq {A u s : ℝ} (hA : A ≤ 1.571) (hu : |u| ≤ 2 * s) :
    majorant A u ^ 2 ≤ A ^ 2 + 2 * A * u + lossCoeff s * u ^ 2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  unfold majorant lossCoeff
  linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg u),
    mul_le_mul_of_nonneg_right (le_of_abs_le hu) (sq_nonneg u),
    mul_le_mul_of_nonneg_right hh (sq_nonneg u)]

variable {n : ℕ} [NeZero n] {a : State} {r : Row} {f : Fields n}

namespace FieldData

theorem majorant_rms (h : FieldData a f) (ha : Spectral a)
    (hr : r.Valid) (hb : Ready a r) (hn : r.initial = false) :
    RMS (fun i => majorant (Box.amplitude n) (f.ω i)) r.amp := by
  obtain ⟨hp, hc, _⟩ := hr.next hn
  have hA := (amplitude_bounds (h.order_ge ha)).2
  have h₀ := Box.amplitude_pos (n := n) (by have := h.order_ge ha; omega)
  have hs := hr.s₀
  have hL : 0 ≤ lossCoeff r.box.s := by unfold lossCoeff; positivity
  have hu := (h.omega.mono (show 0.25 * a.S ≤ 0.25 * r.box.s by linarith only [hb.angle])).sq
  have hv := mean_le (fun i => majorant_sq hA (h.w_le hb i))
  rw [mean_add, mean_add, mean_const, mean_mul, mean_mul, Fields.omega_zero] at hv
  refine ⟨hp, hv.trans (le_trans ?_ hc)⟩
  change _ ≤ 1.571 ^ 2 + lossCoeff r.box.s * 8 * r.box.s ^ 2 / 128
  linarith only [pow_le_pow_left₀ h₀.le hA 2, mul_le_mul_of_nonneg_left hu hL]

theorem radial_majorant (h : FieldData a f) (ha : Spectral a)
    (hr : r.Valid) (hb : Ready a r) (i : Fin n) :
    |f.q i| * (1 - r.t ^ 2 / 2) ≤ majorant (Box.amplitude n) (f.ω i) + |f.h i * f.p i| := by
  unfold majorant
  linarith only [(h.slots i).profile (h.order_ge ha) hr (h.w_le hb i) (h.h_le ha hb i),
    le_of_abs_le (radial_error (h.order_ge ha) (f.ω i))]

theorem q_bound (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hQ : a.Q ≤ 2.05) : a.Q ≤ r.q := by
  by_cases hs : r.initial = true
  · exact hQ.trans (hr.start hs).1
  have hn : r.initial = false := Bool.eq_false_iff.mpr hs
  have hn₀ := ha.pos
  have hs₀ := hr.s₀
  have hp := (h.p_rms hb).mul (by positivity : 0 ≤ 4.32 * r.box.s / a.n) (h.h_le' ha hb hn)
  have hv : RMS (fun i => (1 - r.t ^ 2 / 2) * f.q i)
      (r.amp + 4.32 * r.box.s / a.n * (r.box.p + 0.0815 * (a.n * a.W))) := by
    apply ((h.majorant_rms ha hr hb hn).add hp.abs_list).major
    intro i
    rw [abs_mul, abs_of_pos hr.den₀, mul_comm]
    exact h.radial_majorant ha hr hb i
  have h₁ := hv.lower (mul_nonneg hr.den₀.le ha.radial₀) (by
    simp only [mul_pow, mean_mul, h.radial, le_refl])
  have h₂ : 4.32 * r.box.s / a.n * (r.box.p + 0.0815 * (a.n * a.W)) ≤
      4.32 * r.box.s * (r.box.p / 128 + 0.0815 * r.box.w) := by
    have hp' := div_le_div_of_nonneg_left hr.p₀ (by norm_num : (0 : ℝ) < 128) ha.order
    rw [show 4.32 * r.box.s / a.n * (r.box.p + 0.0815 * (a.n * a.W)) =
        4.32 * r.box.s * (r.box.p / a.n + 0.0815 * a.W) by field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hp', hb.free]
  unfold Row.amp at h₁
  apply le_of_mul_le_mul_left _ hr.den₀
  linarith only [h₁, h₂]

theorem q_peak (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (hn : r.initial = false) (i : Fin n) : |f.q i| + 1.415 * a.P ≤ r.X := by
  have hn₀ := ha.pos
  have hs₀ := hr.s₀
  have h₁ := (h.slots i).profile (h.order_ge ha) hr (h.w_le hb i) (h.h_le ha hb i)
  have h₂ := (h.slots i).radial_bounds (h.order_ge ha) hr (h.w_le hb i)
  have h₃ : |f.h i * f.p i| ≤ 4.32 * r.box.s *
      (1.415 * r.box.p / 128 + 0.653 * r.box.w) := by
    rw [abs_mul]
    apply (mul_le_mul (h.h_le' ha hb hn i) (h.p_peak ha hb i) (abs_nonneg _) (by positivity)).trans
    rw [show 4.32 * r.box.s / a.n * (1.415 * r.box.p + 0.653 * (a.n * r.box.w)) =
        4.32 * r.box.s * (1.415 * r.box.p / a.n + 0.653 * r.box.w) by field_simp]
    have hp := hr.p₀
    gcongr
    exact ha.order
  have h₄ : |f.q i| ≤ r.sec * r.D + r.sec * 4.32 * r.box.s *
      (1.415 * r.box.p / 128 + 0.653 * r.box.w) := by
    apply le_trans ((le_div_iff₀ hr.den₀).mpr (h₁.trans (add_le_add h₂.2.2 h₃)))
    unfold Row.sec
    exact le_of_eq (by ring)
  apply le_trans _ (hr.next hn).2.2
  unfold Row.size
  linarith only [h₄, hb.first]

end FieldData

end Erdos1045.Frozen
