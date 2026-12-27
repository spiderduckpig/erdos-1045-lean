module

public import Diameter.BaseGreenGrid
import Diameter.BuildAfterFourierCurve

/-!
# Midpoint quadrature on the quarter grid

The central cells cover all but the first half cell and, when m is even,
the last half cell. The latter contributes half its endpoint value.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset Trapezoid
open MeasureTheory (volume)

namespace Trap

variable {m j : ℕ} {f : ℝ → ℝ} {C : ℝ}

theorem cell_right_le (hm : 64 ≤ m) (hj : j ≤ h m) :
    b m * j + b m / 2 ≤ L := by
  have hle := site_le (b_pos hm).le hj
  rcases final_cases hm with h | h <;> linarith [b_pos hm, b_eq m]

theorem subintegrable (hf : ContinuousOn f (Set.Icc (b m / 2) L))
    {x y : ℝ} (hx : b m / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    IntervalIntegrable f volume x y := by
  have h := hf.mono (Set.Icc_subset_Icc hx hy)
  rw [← Set.uIcc_of_le hxy] at h
  exact h.intervalIntegrable

theorem composite_full (hm : 64 ≤ m)
    (hf : ContinuousOn f (Set.Icc (b m / 2) L))
    (hfull : ∀ t : ℝ, b m ≤ t → t + b m / 2 ≤ L →
      b m * f t ≤ (∫ x in (t-b m/2)..(t+b m/2), f x) + C*(b m)^3/24)
    (hj : j ≤ h m) :
    b m * (∑ k ∈ Icc 1 j, f (b m * k)) ≤
      (∫ x in (b m / 2)..(b m * j + b m / 2), f x) + b m * j * C * b m ^ 2 / 24 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hb := b_pos hm
    have hr := cell_right_le hm hj
    have ht : b m ≤ b m * (↑(j+1) : ℝ) := by
      simpa using site_le hb.le (show 1 ≤ j + 1 by omega)
    have he : b m * (↑(j+1) : ℝ) - b m / 2 = b m * j + b m / 2 := by push_cast; ring
    have hl : b m / 2 ≤ b m * j + b m / 2 :=
      le_add_of_nonneg_left (by positivity)
    have hmid : b m * j + b m / 2 ≤ b m * (↑(j+1) : ℝ) + b m / 2 :=
      add_le_add (site_le hb.le (Nat.le_succ j)) le_rfl
    have HI := intervalIntegral.integral_add_adjacent_intervals
      (subintegrable hf le_rfl hl (cell_right_le hm hj'))
      (subintegrable hf hl hmid hr)
    have hcell := hfull _ ht hr
    rw [he] at hcell
    rw [sum_Icc_succ_top (by omega : 1 ≤ j + 1), mul_add, ← HI]
    refine (add_le_add (ih hj') hcell).trans ?_
    exact le_of_eq (by push_cast; ring)

theorem even_cells (hm : 64 ≤ m) (he : Even m) :
    b m * ((m / 2 : ℕ) : ℝ) = L ∧ b m * h m + b m / 2 = L - b m / 2 := by
  have he' : m % 2 = 0 := Nat.even_iff.mp he
  have h₁ : 2 * ((m / 2 : ℕ) : ℝ) = m := by
    exact_mod_cast (show 2 * (m / 2) = m by omega)
  have h₂ : 2 * (h m : ℝ) + 2 = m := by
    exact_mod_cast (show 2 * h m + 2 = m by unfold h; omega)
  unfold L
  constructor <;> linarith [congrArg (b m * ·) h₁, congrArg (b m * ·) h₂, b_mul hm]

theorem odd_cells (hm : 64 ≤ m) (he : ¬ Even m) :
    b m * h m + b m / 2 = L := by
  have he' : m % 2 ≠ 0 := mt Nat.even_iff.mpr he
  have h₁ : 2 * (h m : ℝ) + 1 = m := by
    exact_mod_cast (show 2 * h m + 1 = m by unfold h; omega)
  unfold L
  linarith [congrArg (b m * ·) h₁, b_mul hm]

end Trap

open Trap in
theorem composite_midpoint {m : ℕ} {f : ℝ → ℝ} {C : ℝ} (hm : 64 ≤ m)
    (hf : ContinuousOn f (Set.Icc (b m / 2) (π / 2)))
    (hfull : ∀ t : ℝ, b m ≤ t → t + b m / 2 ≤ π / 2 →
      b m * f t ≤ (∫ x in (t-b m/2)..(t+b m/2), f x) + C*(b m)^3/24)
    (hhalf : b m / 2 * f (π / 2) ≤ (∫ x in (π/2-b m/2)..(π/2), f x) + C*(b m)^3/48)
    (hc : 0 ≤ C) :
    b m * starred m (fun j => f (b m * j)) ≤
      (∫ x in (b m/2)..(π/2), f x) + (π/2)*C*(b m)^2/24 := by
  have hsum := composite_full hm hf hfull (le_refl (h m))
  have hb := b_pos hm
  have hcost := mul_nonneg hc (sq_nonneg (b m))
  by_cases he : Even m
  · obtain ⟨hmid, hend⟩ := even_cells hm he
    unfold L at hmid hend
    have hl : b m / 2 ≤ π / 2 - b m / 2 := by
      rw [← hend]
      exact le_add_of_nonneg_left (by positivity)
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (subintegrable hf le_rfl hl (by unfold L; linarith))
      (subintegrable hf hl (by unfold L; linarith) le_rfl)
    unfold L at hi
    rw [starred, ite_eq_left he, hmid, mul_add, ← hi]
    rw [hend] at hsum
    have haux : b m * h m + b m / 2 ≤ π / 2 := by linarith
    linarith only [hsum, hhalf, mul_le_mul_of_nonneg_right haux hcost]
  · have hend := odd_cells hm he
    unfold L at hend
    rw [starred, ite_eq_right he, add_zero]
    rw [hend] at hsum
    exact hsum.trans (add_le_add le_rfl (by
      have haux : b m * h m ≤ π / 2 := by linarith
      linarith only [mul_le_mul_of_nonneg_right haux hcost]))

end Erdos1045.Box.Green
