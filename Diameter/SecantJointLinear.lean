module

public import Diameter.Defs
public import Diameter.SecantJointDefs
import Diameter.BuildAfterSecantJointSector

/-!
# First variation about the regular vertices

Reflection about each vertex evaluates the sum of reciprocal chord
vectors. At a unit matching the resulting first variation is quadratic
in the matching displacement.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Joint

open Finset
open scoped ComplexConjugate

variable {n m : ℕ} [NeZero n] [NeZero m]

private theorem reciprocal (i j : Fin n) :
    (2 / (grid i - grid j) + 2 / (grid i - grid (i+i-j))) * grid i =
      2 - (if j = i then 2 else 0) := by
  by_cases hij : j = i
  · subst j
    simp
  rw [ite_eq_right hij, sub_zero]
  have ha : grid i - grid j ≠ 0 := sub_ne_zero.mpr (grid_injective.ne (Ne.symm hij))
  have hb : grid i - grid (i+i-j) ≠ 0 := by
    apply sub_ne_zero.mpr
    apply grid_injective.ne
    intro h
    have := congrArg (fun k ↦ k + j) h
    exact hij (add_left_cancel (by simpa using this : i + j = i + i))
  have hc : grid (i+i-j) * grid j = grid i * grid i := by
    rw [← grid_add, sub_add_cancel, grid_add]
  field_simp
  linear_combination -hc

theorem sum_reciprocal (i : Fin n) :
    ∑ j : Fin n, (2 / (grid i - grid j)) = ((n : ℂ) - 1) * conj (grid i) := by
  let f (j : Fin n) := 2 / (grid i - grid j)
  have hr : (∑ j, f (i+i-j)) = ∑ j, f j := Equiv.sum_comp (Equiv.subLeft (i+i)) f
  have h := sum_congr (s₁ := univ) rfl fun j _ ↦ reciprocal i j
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  change ((∑ j, f j) + ∑ j, f (i+i-j)) * grid i =
    (n : ℂ) * 2 - ∑ j : Fin n, if j = i then (2 : ℂ) else 0 at h
  rw [hr, sum_ite_eq', ite_eq_left (mem_univ _)] at h
  have hn : grid i ≠ 0 := by exact norm_ne_zero_iff.mp (by simp)
  have hg : conj (grid i) * grid i = 1 := by
    rw [mul_comm, Complex.mul_conj', norm_grid]; simp
  apply mul_right_cancel₀ hn
  rw [mul_assoc, hg, mul_one]
  change (∑ j, f j) * grid i = (n : ℂ) - 1
  linear_combination h / 2

theorem linear_grid (y : Fin n → ℂ) :
    linear grid y = ((n : ℝ) - 1) * ∑ i, (y i * conj (grid i)).re := by
  rw [linear, ← Stationary.logForce_pairing, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Stationary.logForce, map_sum, Complex.conj_conj, sum_reciprocal]
  rw [mul_left_comm, Complex.mul_re]
  simp

theorem linear_match {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}
    (hc : Contacts z (Word.endpoints s)) :
    let y := z - reference s
    linear grid y = -(2 * (m : ℝ) - 1) * ∑ i, (radial grid y i ^ 2 + tangent grid y i ^ 2) := by
  let y := z - reference s
  have he (i : Fin m) :
      (y (slot i) * conj (grid (slot i))).re +
      (y (slot i + Word.half m) * conj (grid (slot i + Word.half m))).re =
      2 * (matched grid y i).re := by
    rw [grid_opposite, map_neg, matched, diameter, div_mul_eq_mul_div]
    simp only [mul_neg, Complex.neg_re, Complex.div_ofNat_re, sub_mul, Complex.sub_re]
    ring
  have h (i : Fin m) : 2 * (matched grid y i).re =
      -(radial grid y i ^ 2 + tangent grid y i ^ 2) := by
    have hi := (grid_frame m).norm_matched hc i
    have hz := (Complex.normSq_eq_norm_sq (matched grid z i)).symm
    rw [Complex.normSq_apply] at hz
    rw [hi] at hz
    dsimp only [radial, tangent, y, reference]
    rw [matched_sub, matched_lift, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im]
    linarith only [hz]
  dsimp only
  rw [linear_grid, sum_slot, Nat.cast_mul, Nat.cast_ofNat, neg_mul, ← mul_neg]
  congr 1
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ (he i).trans (h i)

end Erdos1045.Secant.Joint
