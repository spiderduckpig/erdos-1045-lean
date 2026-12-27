module

public import Diameter.PerimeterPatches
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real Set MeasureTheory

variable {u l c r : ℝ}

/-- All integral comparisons use positive lower endpoints. -/
def area (u l r : ℝ) : ℝ := ∫ x in l..r, |H u x|

theorem H_int (u : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ π/2) :
    IntervalIntegrable (H u) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlr]
  exact fun t ht => (deriv_H u (hl.trans_le ht.1) (ht.2.trans hr)).continuousAt.continuousWithinAt

theorem area_add (u : ℝ) (hl : 0 < l) (hlc : l ≤ c) (hcr : c ≤ r) (hr : r ≤ π/2) :
    area u l c + area u c r = area u l r :=
  intervalIntegral.integral_add_adjacent_intervals
    (H_int u hl hlc (hcr.trans hr)).abs (H_int u (hl.trans_le hlc) hcr hr).abs

theorem A_sub (u : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ π/2) :
    (∫ x in l..r, H u x) = A u r - A u l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (H_int u hl hlr hr)
  rw [uIcc_of_le hlr]
  exact fun t ht => deriv_A u (hl.trans_le ht.1) (ht.2.trans hr)

theorem patches_area {w z p q : ℚ} (hw : |(w:ℝ)| ≤ 1)
    (hz : (z:ℝ) = 1 ∨ (z:ℝ) = -1) {cs : List ℚ} (h : patches w z p q cs = true) :
    area w (node p) (node q) ≤
      (z : ℝ) * (A w (node p) - A w (node q)) + 0.00002 * (node q - node p) := by
  obtain ⟨hp, hpq, hq, hh⟩ := patches_sound hw hz h
  have hi := H_int w (node_pos hp) (node_mono hpq) (node_le hq)
  have hd : IntervalIntegrable (fun t => 0.00002 - (z:ℝ) * H w t) volume (node p) (node q) :=
    intervalIntegrable_const.sub (hi.const_mul _)
  refine (intervalIntegral.integral_mono_on (node_mono hpq) hi.abs hd ?_).trans_eq ?_
  · intro x hx
    have hx' := hh x hx
    apply abs_le.mpr
    rcases hz with hz | hz <;> rw [hz] at hx' ⊢ <;> constructor <;> linarith only [hx']
  · rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      A_sub w (node_pos hp) (node_mono hpq) (node_le hq), smul_eq_mul]
    ring

theorem A_low {w p v : ℚ} (h : (checks p && decide (v ≤ (pointA w p).lo)) = true) :
    (v:ℝ) ≤ A w (node p) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Rat.cast_le.mpr h.2).trans (point_bounds w p h.1).2.1

theorem A_high {w p v : ℚ} (h : (checks p && decide ((pointA w p).hi ≤ v)) = true) :
    A w (node p) ≤ (v:ℝ) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact (point_bounds w p h.1).2.2.trans (Rat.cast_le.mpr h.2)

theorem node_first : node 0.032 = 0.032 * (π/2) := by
  unfold node
  rw [Rat.cast_ofScientific]

theorem node_last : node 1 = π/2 := by simp [node]

end Erdos1045.Box.Green.Support
