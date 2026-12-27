module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterEvenWindow

/-!
# Trapezoid errors for a derivative of bounded variation

On each half of an interval, monotonicity bounds the first centered moment
of an increasing function by those of its endpoint values. Apply this twice
to a derivative expressed as a difference of two increasing functions.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Trapezoid

open Set intervalIntegral
open MeasureTheory (volume)

variable {l r c d b : ℝ} {u g P Q : ℝ → ℝ}

def moment (u : ℝ → ℝ) (l r c : ℝ) : ℝ := ∫ x in l..r, (x - c) * u x

theorem moment_const (l r c w : ℝ) :
    moment (fun _ => w) l r c = ((r ^ 2 - l ^ 2) / 2 - (r-l)*c) * w := by
  rw [moment, integral_mul_const, integral_sub (f := fun x : ℝ => x) (g := fun _ => c)
    (continuous_id.intervalIntegrable _ _)
    intervalIntegrable_const, integral_id, integral_const]
  simp

theorem moment_integrable (hlr : l ≤ r) (hu : MonotoneOn u (Icc l r)) (c : ℝ) :
    IntervalIntegrable (fun x => (x - c) * u x) volume l r := by
  rw [← uIcc_of_le hlr] at hu
  exact hu.intervalIntegrable.continuousOn_mul
    (continuous_id.sub continuous_const).continuousOn

theorem moment_left (hlc : l ≤ c) (hu : MonotoneOn u (Icc l c)) :
    moment (fun _ => u c) l c c ≤ moment u l c c ∧
    moment u l c c ≤ moment (fun _ => u l) l c c := by
  have hu' := moment_integrable hlc hu c
  have hc (w : ℝ) : IntervalIntegrable (fun x => (x-c)*w) volume l c :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
  refine ⟨integral_mono_on hlc (hc _) hu' ?_, integral_mono_on hlc hu' (hc _) ?_⟩
  · intro x hx
    exact mul_le_mul_of_nonpos_left (hu hx (right_mem_Icc.mpr hlc) hx.2) (sub_nonpos.mpr hx.2)
  · intro x hx
    exact mul_le_mul_of_nonpos_left (hu (left_mem_Icc.mpr hlc) hx hx.1) (sub_nonpos.mpr hx.2)

theorem moment_right (hcr : c ≤ r) (hu : MonotoneOn u (Icc c r)) :
    moment (fun _ => u c) c r c ≤ moment u c r c ∧
    moment u c r c ≤ moment (fun _ => u r) c r c := by
  have hu' := moment_integrable hcr hu c
  have hc (w : ℝ) : IntervalIntegrable (fun x => (x-c)*w) volume c r :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
  refine ⟨integral_mono_on hcr (hc _) hu' ?_, integral_mono_on hcr hu' (hc _) ?_⟩
  · intro x hx
    exact mul_le_mul_of_nonneg_left (hu (left_mem_Icc.mpr hcr) hx hx.1) (sub_nonneg.mpr hx.1)
  · intro x hx
    exact mul_le_mul_of_nonneg_left (hu hx (right_mem_Icc.mpr hcr) hx.2) (sub_nonneg.mpr hx.1)

theorem moment_bounds (hlr : l ≤ r) (hu : MonotoneOn u (Icc l r)) :
    0 ≤ moment u l r ((l+r)/2) ∧ moment u l r ((l+r)/2) ≤ (r-l)^2/8 * (u r-u l) := by
  let t := (l+r)/2
  have hlt : l ≤ t := by unfold t; linarith
  have htr : t ≤ r := by unfold t; linarith
  have hl := hu.mono (Icc_subset_Icc_right htr : Icc l t ⊆ Icc l r)
  have hr := hu.mono (Icc_subset_Icc_left hlt : Icc t r ⊆ Icc l r)
  have he : moment u l r t = moment u l t t + moment u t r t :=
    (integral_add_adjacent_intervals (moment_integrable hlt hl t)
      (moment_integrable htr hr t)).symm
  obtain ⟨hl₀, hl₁⟩ := moment_left hlt hl
  obtain ⟨hr₀, hr₁⟩ := moment_right htr hr
  rw [he]
  constructor
  · refine le_trans ?_ (add_le_add hl₀ hr₀)
    rw [moment_const, moment_const]
    unfold t
    exact le_of_eq (by ring)
  · refine (add_le_add hl₁ hr₁).trans ?_
    rw [moment_const, moment_const]
    unfold t
    exact le_of_eq (by ring)

/-- Only the open interval needs the derivative formula. -/
structure Control (g P Q : ℝ → ℝ) (l r : ℝ) : Prop where
  cont : ContinuousOn g (Icc l r)
  inc : MonotoneOn P (Icc l r)
  dec : MonotoneOn Q (Icc l r)
  deriv : ∀ x ∈ Ioo l r, HasDerivAt g (P x - Q x) x

theorem Control.restrict (H : Control g P Q l r) (hl : l ≤ c) (hr : d ≤ r) :
    Control g P Q c d := by
  have hs := Icc_subset_Icc hl hr
  exact ⟨H.cont.mono hs, H.inc.mono hs, H.dec.mono hs, fun x hx =>
    H.deriv x ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩⟩

theorem Control.integrable (H : Control g P Q l r) (hlr : l ≤ r) :
    IntervalIntegrable g volume l r := by
  have hc := H.cont
  rw [← uIcc_of_le hlr] at hc
  exact hc.intervalIntegrable

def gap (g : ℝ → ℝ) (l r : ℝ) : ℝ :=
  (r-l)/2 * (g l + g r) - ∫ x in l..r, g x

theorem Control.gap_eq (H : Control g P Q l r) (hlr : l ≤ r) :
    gap g l r = moment P l r ((l+r)/2) - moment Q l r ((l+r)/2) := by
  let t := (l+r)/2
  have hp := H.inc
  have hq := H.dec
  have hc := H.cont
  rw [← uIcc_of_le hlr] at hp hq hc
  have he := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => x-t) (u' := fun _ => (1 : ℝ)) (v' := fun x => P x - Q x)
    (continuous_id.sub continuous_const).continuousOn hc
    (fun x _ => (hasDerivAt_id' x).sub_const t)
    (by rw [min_eq_left hlr, max_eq_right hlr]; exact H.deriv)
    intervalIntegrable_const (hp.intervalIntegrable.sub hq.intervalIntegrable)
  simp only [mul_sub, one_mul] at he
  rw [integral_sub (moment_integrable hlr H.inc t) (moment_integrable hlr H.dec t)] at he
  unfold gap moment
  rw [he]
  unfold t
  ring

theorem Control.gap_bounds (H : Control g P Q l r) (hlr : l ≤ r) (hlen : r-l ≤ b) :
    -(b^2/8) * (Q r - Q l) ≤ gap g l r ∧ gap g l r ≤ b^2/8 * (P r - P l) := by
  have hsq : (r-l)^2/8 ≤ b^2/8 := by
    gcongr
  have hp := moment_bounds hlr H.inc
  have hq := moment_bounds hlr H.dec
  have hp' := hp.2.trans (mul_le_mul_of_nonneg_right hsq
    (sub_nonneg.mpr (H.inc (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr)))
  have hq' := hq.2.trans (mul_le_mul_of_nonneg_right hsq
    (sub_nonneg.mpr (H.dec (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr)))
  rw [H.gap_eq hlr, neg_mul]
  constructor
  · exact neg_le_sub_iff_le_add.mpr (hq'.trans (le_add_of_nonneg_left hp.1))
  · exact (sub_le_self _ hq.1).trans hp'

end Erdos1045.Trapezoid
