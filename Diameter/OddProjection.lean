module

public import Diameter.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A finite projection bound

Choose one direction for each unoriented edge, sort these directions over a half
turn, then close the list with the antipode of the first direction.  For any edge
the projections along this list attain its length in absolute value.  Their total
variation is therefore at least twice its length.  Each consecutive difference
is itself a scalar multiple of a projection.  Summing over edges and applying
Jensen to the half-gaps gives the sharp constant.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset
open scoped Real

variable {n : ℕ}

/-- Signed projection onto the unit vector of argument θ. -/
def proj (θ : ℝ) (x : ℂ) : ℝ := Real.cos θ * x.re + Real.sin θ * x.im

theorem proj_sub (θ : ℝ) (x y : ℂ) : proj θ (x - y) = proj θ x - proj θ y := by
  simp only [proj, Complex.sub_re, Complex.sub_im]
  ring

theorem proj_eq (θ : ℝ) (x : ℂ) : proj θ x = ‖x‖ * Real.cos (θ - x.arg) := by
  rw [Real.cos_sub, mul_add, mul_left_comm ‖x‖, Complex.norm_mul_cos_arg,
    mul_left_comm ‖x‖, Complex.norm_mul_sin_arg]
  rfl

theorem proj_le_norm (θ : ℝ) (x : ℂ) : proj θ x ≤ ‖x‖ := by
  rw [proj_eq]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)

theorem proj_add_pi (θ : ℝ) (x : ℂ) : proj (θ + π) x = -proj θ x := by
  rw [proj, proj, Real.cos_add_pi, Real.sin_add_pi]
  ring

theorem proj_diff (α β : ℝ) (x : ℂ) :
    proj β x - proj α x =
      2 * Real.sin ((β - α) / 2) * proj ((β + α) / 2 + π / 2) x := by
  unfold proj
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination x.re * Real.cos_sub_cos β α + x.im * Real.sin_sub_sin β α

/-- Direction of an unoriented segment in a closed half turn. -/
def direction (x : ℂ) : ℝ := if x.arg < 0 then x.arg + π else x.arg

theorem direction_mem (x : ℂ) : direction x ∈ Set.Icc (0 : ℝ) π := by
  unfold direction
  split <;> constructor <;> linarith [Complex.neg_pi_lt_arg x, Complex.arg_le_pi x]

theorem abs_proj_direction (x : ℂ) : |proj (direction x) x| = ‖x‖ := by
  have h : proj x.arg x = ‖x‖ := by rw [proj_eq, sub_self, Real.cos_zero, mul_one]
  unfold direction
  split <;> simp [proj_add_pi, h, abs_of_nonneg (norm_nonneg x)]

/-- The chain may have repeated directions, including at the wrap. -/
theorem exists_directions [NeZero n] (e : Fin n → ℂ) :
    ∃ a : ℕ → ℝ, a n = a 0 + π ∧
      (∀ k < n, (a (k + 1) - a k) / 2 ∈ Set.Icc (0 : ℝ) π) ∧
      ∀ i, ∃ k < n, |proj (a k) (e i)| = ‖e i‖ := by
  let v := direction ∘ e
  let σ := Tuple.sort v
  let b := v ∘ σ
  have hb : Monotone b := Tuple.monotone_sort v
  have hmem : ∀ i, b i ∈ Set.Icc (0 : ℝ) π := fun i => direction_mem _
  let a (k : ℕ) := if h : k < n then b ⟨k, h⟩ else b 0 + π
  have ha : ∀ k (hk : k < n), a k = b ⟨k, hk⟩ := fun k hk => dite_eq_left hk
  have hend : a n = b 0 + π := dite_eq_right (lt_irrefl n)
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [hend, ha 0 (NeZero.pos n)]
    rfl
  · intro k hk
    rw [ha k hk]
    have hmemk := hmem ⟨k, hk⟩
    by_cases hk' : k + 1 < n
    · rw [ha _ hk']
      have hle : b ⟨k, hk⟩ ≤ b ⟨k+1, hk'⟩ := hb (Fin.mk_le_mk.mpr (Nat.le_succ _))
      have hmemk' := hmem ⟨k+1, hk'⟩
      constructor <;> linarith [hmemk.1, hmemk'.2, Real.pi_pos]
    · rw [show k + 1 = n by omega, hend]
      have hle : b 0 ≤ b ⟨k, hk⟩ := hb (Fin.zero_le _)
      constructor <;> linarith [hmemk.2, (hmem 0).1, Real.pi_pos]
  · intro i
    refine ⟨(σ.symm i).val, (σ.symm i).isLt, ?_⟩
    rw [ha _ (σ.symm i).isLt]
    change |proj (direction (e (σ (σ.symm i)))) (e i)| = _
    rw [σ.apply_symm_apply, abs_proj_direction]

theorem variation_ge_twice (f : ℕ → ℝ) (hend : f n = -f 0) {k : ℕ} (hk : k ≤ n) :
    2 * |f k| ≤ ∑ j ∈ range n, |f (j+1) - f j| := by
  have hl : |f k - f 0| ≤ ∑ j ∈ range k, |f (j+1) - f j| := by
    rw [← sum_range_sub f k]
    exact abs_sum_le_sum_abs _ _
  have hr : |f n - f k| ≤ ∑ j ∈ Ico k n, |f (j+1) - f j| := by
    rw [← sum_Ico_sub f hk]
    exact abs_sum_le_sum_abs _ _
  rw [← sum_range_add_sum_Ico _ hk]
  refine le_trans ?_ (add_le_add hl hr)
  rw [hend]
  have h := abs_sub (f k - f 0) (-f 0 - f k)
  rw [show f k - f 0 - (-f 0 - f k) = 2 * f k by ring, abs_mul, abs_of_pos two_pos] at h
  exact h

theorem sum_sin_le [NeZero n] (d : ℕ → ℝ) (hd : ∀ k < n, d k ∈ Set.Icc (0 : ℝ) π)
    (hs : (∑ k ∈ range n, d k) = π / 2) :
    (∑ k ∈ range n, Real.sin (d k)) ≤ n * Real.sin (π / (2 * n)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hw : (∑ _k ∈ range n, (n : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have h := strictConcaveOn_sin_Icc.concaveOn.le_map_sum
    (fun _ _ => (inv_pos.mpr hn).le) hw (fun k hk => hd k (mem_range.mp hk))
  simp only [smul_eq_mul, ← mul_sum, hs] at h
  rw [show (n : ℝ)⁻¹ * (π / 2) = π / (2 * n) by field_simp] at h
  exact (inv_mul_le_iff₀ hn).mp h

/-- An arbitrary family of vectors with uniformly bounded total absolute
projection. No convexity or ordering of the vectors is needed here. -/
theorem norm_sum_le_of_proj [NeZero n] (e : Fin n → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ θ : ℝ, (∑ i, |proj θ (e i)|) ≤ C) :
    (∑ i, ‖e i‖) ≤ C * n * Real.sin (π / (2 * n)) := by
  obtain ⟨a, hend, hgap, hdir⟩ := exists_directions e
  let d (k : ℕ) := (a (k + 1) - a k) / 2
  have hd : (∑ k ∈ range n, d k) = π / 2 := by
    simp only [d, div_eq_mul_inv, ← sum_mul, sum_range_sub, hend, add_sub_cancel_left]
  have hsin := sum_sin_le d hgap hd
  have hlow : ∀ i, 2 * ‖e i‖ ≤ ∑ k ∈ range n,
      |proj (a (k+1)) (e i) - proj (a k) (e i)| := by
    intro i
    obtain ⟨k, hk, he⟩ := hdir i
    have ht : proj (a n) (e i) = -proj (a 0) (e i) := by rw [hend, proj_add_pi]
    rw [← he]
    exact variation_ge_twice (fun j => proj (a j) (e i)) ht hk.le
  have hupp : ∀ k ∈ range n, (∑ i, |proj (a (k+1)) (e i) - proj (a k) (e i)|) ≤
      2 * Real.sin (d k) * C := by
    intro k hk
    have hs : 0 ≤ 2 * Real.sin (d k) :=
      mul_nonneg zero_le_two (Real.sin_nonneg_of_mem_Icc (hgap k (mem_range.mp hk)))
    have he (i : Fin n) : |proj (a (k+1)) (e i) - proj (a k) (e i)| =
        2 * Real.sin (d k) * |proj ((a (k+1) + a k) / 2 + π / 2) (e i)| := by
      rw [proj_diff, abs_mul, abs_of_nonneg hs]
    simp_rw [he]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hp _) hs
  have h := sum_le_sum (s := univ) (fun i _ => hlow i)
  rw [← mul_sum, sum_comm] at h
  have hh := h.trans (sum_le_sum hupp)
  rw [← sum_mul, ← mul_sum] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hsin hC]

end Erdos1045.OddCase
