module

public import Diameter.BaseTrap
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Composite trapezoids with a shorter last interval
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Trapezoid

open Finset intervalIntegral

variable {i j : ℕ} {l r c b e e' : ℝ} {g P Q : ℝ → ℝ}

def Between (P Q : ℝ → ℝ) (b l r e : ℝ) : Prop :=
  -(b^2/8) * (Q r - Q l) ≤ e ∧ e ≤ b^2/8 * (P r - P l)

theorem Between.add (h : Between P Q b l c e) (h' : Between P Q b c r e') :
    Between P Q b l r (e + e') := by
  constructor
  · exact le_trans (le_of_eq (by ring)) (add_le_add h.1 h'.1)
  · exact (add_le_add h.2 h'.2).trans (le_of_eq (by ring))

def gridGap (g : ℝ → ℝ) (b : ℝ) (i j : ℕ) : ℝ :=
  b * (∑ k ∈ Icc i j, g (b * k)) - b/2 * (g (b*i) + g (b*j)) -
    ∫ x in b*i..b*j, g x

theorem site_le (hb : 0 ≤ b) (hij : i ≤ j) : b * i ≤ b * j :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hb

theorem Control.grid_bounds (hb : 0 ≤ b) (hij : i ≤ j)
    (H : Control g P Q (b * i) (b * j)) :
    Between P Q b (b * i) (b * j) (gridGap g b i j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have he : gridGap g b i i = 0 := by
      simp [gridGap]
      ring
    simp [he, Between]
  | succ j hij ih =>
    have h₁ := site_le hb hij
    have h₂ := site_le hb (Nat.le_succ j)
    have hl := H.restrict le_rfl h₂
    have hr := H.restrict h₁ le_rfl
    have he : gridGap g b i (j+1) = gridGap g b i j + gap g (b*j) (b*(j+1 : ℕ)) := by
      rw [gridGap, gridGap, gap, sum_Icc_succ_top (hij.trans (Nat.le_succ j)),
        ← integral_add_adjacent_intervals (hl.integrable h₁) (hr.integrable h₂)]
      push_cast
      ring
    rw [he]
    exact (ih hl).add (hr.gap_bounds h₂ (by push_cast; exact le_of_eq (by ring)))

/-- The last interval may have any length at most b. The unweighted sum
then requires an endpoint correction even though g vanishes at r. -/
theorem Control.end_bounds (hb : 0 ≤ b) (hij : i ≤ j) (hj : b * j ≤ r)
    (hlen : r - b * j ≤ b) (H : Control g P Q (b * i) r) (hz : g r = 0) :
    Between P Q b (b * i) r
      (b * (∑ k ∈ Icc i j, g (b * k)) - b/2 * g (b*i) -
        (b - (r - b*j))/2 * g (b*j) - ∫ x in b*i..r, g x) := by
  have h₁ := site_le hb hij
  have hl := H.restrict le_rfl hj
  have hr := H.restrict h₁ le_rfl
  have hs := (hl.grid_bounds hb hij).add (hr.gap_bounds hj hlen)
  rw [gridGap, gap, hz] at hs
  rw [← integral_add_adjacent_intervals (hl.integrable h₁) (hr.integrable hj)]
  convert hs using 1
  ring

end Erdos1045.Trapezoid
