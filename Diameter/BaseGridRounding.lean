module

public import Diameter.BaseGridCore
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Positivity

/-!
# Rounding without losing feasibility

First contract by (k+1)/(k+3). Rounding both coordinates down then moves each
point by at most 2/(k+3), so each pair uses at most the slack from contraction.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Grid

variable {n k : ℕ}

def shrink (k : ℕ) : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 3)

theorem shrink_nonneg (k : ℕ) : 0 ≤ shrink k := by
  unfold shrink
  positivity

theorem shrink_add (k : ℕ) : shrink k + 2 / ((k : ℝ) + 3) = 1 := by
  rw [shrink, ← add_div, show (k : ℝ) + 1 + 2 = k + 3 by ring]
  exact div_self (by positivity)

theorem exists_coord (k : ℕ) (x : ℝ) (hx : |x| ≤ 2) :
    ∃ a : Coord k, |(coord a : ℝ) - shrink k * x| ≤ 1 / ((k : ℝ) + 3) := by
  let t := ((k : ℝ) + 1) * (x + 2)
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  have ht : 0 ≤ t := mul_nonneg (by positivity) (by linarith)
  have ht' : ⌊t⌋₊ ≤ 4 * (k + 1) := by
    apply Nat.floor_le_of_le
    push_cast
    dsimp [t]
    nlinarith
  refine ⟨⟨⌊t⌋₊, Nat.lt_succ_of_le ht'⟩, ?_⟩
  unfold coord shrink
  push_cast
  rw [div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (k : ℝ) + 3)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change |(⌊t⌋₊ : ℝ) - 2 * (k + 1) - (k + 1) * x| ≤ 1
  have he : (⌊t⌋₊ : ℝ) - 2 * (k + 1) - (k + 1) * x = ⌊t⌋₊ - t := by
    dsimp [t]
    ring
  rw [he]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le ht]⟩

theorem exists_site (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ∃ a : Point k, ‖site a - (shrink k : ℂ) * z‖ ≤ 2 / ((k : ℝ) + 3) := by
  obtain ⟨a, ha⟩ := exists_coord k z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨b, hb⟩ := exists_coord k z.im ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨(a, b), (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  simp only [site, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact (add_le_add ha hb).trans_eq (by ring)

theorem round_pair {z w : ℂ} {a b : Point k} (hd : ‖z - w‖ ≤ 2)
    (ha : ‖site a - (shrink k : ℂ) * z‖ ≤ 2 / ((k : ℝ) + 3))
    (hb : ‖site b - (shrink k : ℂ) * w‖ ≤ 2 / ((k : ℝ) + 3)) :
    ‖site a - site b‖ ≤ 2 ∧
      ‖z - w‖ - ‖site a - site b‖ ≤ 2 * (4 / ((k : ℝ) + 3)) := by
  have hc : |‖site a - site b‖ - shrink k * ‖z - w‖| ≤ 4 / ((k : ℝ) + 3) := by
    rw [← Complex.norm_of_nonneg (shrink_nonneg k), ← norm_mul, mul_sub]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have hs := shrink_add k
  have hs' : 0 ≤ 1 - shrink k := by
    linarith [show (0 : ℝ) ≤ 2 / ((k : ℝ) + 3) by positivity]
  have h4 : 4 / ((k : ℝ) + 3) = 2 * (2 / ((k : ℝ) + 3)) := by ring
  obtain ⟨h₁, h₂⟩ := abs_le.mp hc
  constructor
  · linarith [mul_le_mul_of_nonneg_left hd (shrink_nonneg k)]
  · linarith [mul_le_mul_of_nonneg_left hd hs']

theorem exists_feasible (k : ℕ) {z : Fin n → ℂ} (hf : Feasible z)
    (hz : ∀ i, ‖z i‖ ≤ 2) :
    ∃ p : Fin n → Point k, Feasible (site ∘ p) ∧
      ∀ i j, ‖z i - z j‖ - ‖site (p i) - site (p j)‖ ≤ 2 * (4 / ((k : ℝ) + 3)) := by
  choose p hp using fun i => exists_site k (z i) (hz i)
  have h (i j : Fin n) := round_pair (hf i j) (hp i) (hp j)
  exact ⟨p, fun i j => (h i j).1, fun i j => (h i j).2⟩

end Erdos1045.Grid
