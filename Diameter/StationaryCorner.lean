module

public import Diameter.StationarySine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Diameter.BuildAfterFourierBand

/-! # Inverting a two-angle chord on the open upper semicircle -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Corner

open Real Filter
open scoped Topology

def mid (z : ℂ) : ℝ := (z / Complex.I).arg

def gap (z : ℂ) : ℝ := arcsin (‖z‖/2)

def left (z : ℂ) := mid z - gap z

def right (z : ℂ) := mid z + gap z

theorem reconstruct {z : ℂ} (h : ‖z‖ ≤ 2) : segment (left z) (right z) = z := by
  rw [segment_midpoint, right, left, show (mid z + gap z - (mid z - gap z))/2 = gap z by ring,
    show (mid z - gap z + (mid z + gap z))/2 = mid z by ring, gap,
    sin_arcsin (by linarith [norm_nonneg z]) (by linarith), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_right_comm, mid, ray]
  have hv := Complex.norm_mul_exp_arg_mul_I (z / Complex.I)
  rw [norm_div, Complex.norm_I, div_one] at hv
  rw [hv, div_mul_cancel₀ _ Complex.I_ne_zero]

variable {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π)

include ha hab hb

theorem len : 0 < ‖segment a b‖ ∧ ‖segment a b‖ < 2 := by
  rw [norm_segment _ _ hab.le (by linarith)]
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < (b-a)/2 by linarith) (by linarith)
  have hlt := strictMonoOn_sin
    (show (b-a)/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩)
    (show π/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, le_rfl⟩) (by linarith)
  rw [sin_pi_div_two] at hlt
  constructor <;> linarith

theorem mid_eq : mid (segment a b) = (a+b)/2 := by
  have hpos : 0 < 2 * sin ((b-a)/2) :=
    mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [mid, segment_midpoint, mul_right_comm, mul_div_cancel_right₀ _ Complex.I_ne_zero,
    Complex.arg_real_mul _ hpos, ray, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I (θ := (a+b)/2) ⟨by linarith, by linarith⟩

theorem gap_eq : gap (segment a b) = (b-a)/2 := by
  rw [gap, norm_segment _ _ hab.le (by linarith), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    arcsin_sin (by linarith) (by linarith)]

theorem recover : left (segment a b) = a ∧ right (segment a b) = b := by
  rw [left, right, mid_eq ha hab hb, gap_eq ha hab hb]
  constructor <;> ring

theorem smooth : DifferentiableAt ℝ left (segment a b) ∧
    DifferentiableAt ℝ right (segment a b) := by
  obtain ⟨hl,hu⟩ := len ha hab hb
  have hz := norm_pos_iff.mp hl
  have hm : segment a b / Complex.I ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, div_ne_zero hz Complex.I_ne_zero⟩
    change mid (segment a b) ≠ π
    rw [mid_eq ha hab hb]
    linarith
  have hmid : DifferentiableAt ℝ mid (segment a b) := by
    have hd : DifferentiableAt ℝ (fun z : ℂ => z / Complex.I) (segment a b) :=
      by simp only [div_eq_mul_inv]; exact differentiableAt_id.mul_const _
    have hf := ((Complex.differentiableAt_log hm).restrictScalars ℝ).comp (segment a b) hd
    have hi := Complex.imCLM.differentiableAt.comp (segment a b) hf
    simp only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] at hi
    exact hi
  have hgap : DifferentiableAt ℝ gap (segment a b) := by
    have hd : DifferentiableAt ℝ (fun z : ℂ => ‖z‖/2) (segment a b) :=
      by simp only [div_eq_mul_inv]; exact (differentiableAt_id.norm ℂ hz).mul_const _
    exact ((differentiableAt_arcsin (x := ‖segment a b‖/2)).mpr ⟨by linarith,by linarith⟩).comp (segment a b) hd
  exact ⟨hmid.sub hgap,hmid.add hgap⟩

end Erdos1045.Sine.Corner
