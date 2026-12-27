module

public import Diameter.StationaryMotion
public import Mathlib.Order.Interval.Set.Monotone
public import Mathlib.Tactic.LinearCombination

/-! # Two distinguished interior block starts and the closure equation -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Corner

open Coeff Finset

variable {c : List ℕ}

theorem starts_strict (hp : ∀ k ∈ c, 0 < k) : StrictMonoOn (start c) (Set.Iic c.length) := by
  refine strictMonoOn_Iic_of_lt_succ fun i hi => ?_
  change (c.take i).sum < (c.take (i+1)).sum
  rw [List.sum_take_succ _ _ hi]
  exact Nat.lt_add_of_pos_right (hp _ (List.getElem_mem hi))

theorem starts_lt (hp : ∀ k ∈ c, 0 < k) {i j : ℕ} (hij : i < j) (hj : j ≤ c.length) :
    start c i < start c j :=
  starts_strict hp (Set.mem_Iic.mpr (hij.le.trans hj)) (Set.mem_Iic.mpr hj) hij

theorem starts_bounds (hp : ∀ k ∈ c, 0 < k) (hl : 3 ≤ c.length) :
    0 < start c 1 ∧ start c 1 < start c 2 ∧ start c 2 < c.sum := by
  refine ⟨starts_lt (i := 0) hp (by decide) (by omega), starts_lt hp (by decide) (by omega), ?_⟩
  simpa only [start, List.take_length] using
    starts_lt (i := 2) (j := c.length) hp (by omega) le_rfl

def adjust (c : List ℕ) (f : ℕ → ℝ) (z : ℂ) (i : ℕ) : ℝ :=
  if i = start c 1 then left z else if i = start c 2 then right z else f i

theorem adjust_closed (hp : ∀ k ∈ c, 0 < k) (hl : 3 ≤ c.length)
    (f : ℕ → ℝ) {z : ℂ}
    (hr : segment (left z) (right z) = segment (f (start c 1)) (f (start c 2)) -
      vertexValue c f c.length) : vertexValue c (adjust c f z) c.length = 0 := by
  let delta (i : ℕ) := ray (adjust c f z (start c i)) - ray (f (start c i))
  have h₁ : 1 ∈ range c.length := mem_range.mpr (by omega)
  have h₂ : 2 ∈ range c.length := mem_range.mpr (by omega)
  have hne := (starts_bounds hp hl).2.1.ne
  have he (i : ℕ) (hi : i ∈ range c.length) :
      (-1:ℂ)^i * ray (adjust c f z ((c.take i).sum)) =
        (-1:ℂ)^i * ray (f ((c.take i).sum)) +
          (if 1 = i then -delta 1 else 0) + (if 2 = i then delta 2 else 0) := by
    by_cases h : 1 = i
    · subst i
      norm_num [delta,start]
      ring
    by_cases hk : 2 = i
    · subst i
      norm_num [delta,start]
    have hm : i ∈ Set.Iic c.length := Set.mem_Iic.mpr (mem_range.mp hi).le
    have h₃ : start c i ≠ start c 1 := fun he =>
      h ((starts_strict hp).injOn hm (Set.mem_Iic.mpr (by omega)) he).symm
    have h₄ : start c i ≠ start c 2 := fun he =>
      hk ((starts_strict hp).injOn hm (Set.mem_Iic.mpr (by omega)) he).symm
    unfold start at h₃ h₄
    simp [adjust,start,h,hk,h₃,h₄]
  rw [vertexValue, sum_congr rfl he, sum_add_distrib, sum_add_distrib, sum_ite_eq,
    sum_ite_eq, ite_eq_left h₁, ite_eq_left h₂]
  change vertexValue c f c.length + -delta 1 + delta 2 = 0
  simp only [delta,adjust,ite_true,ite_false,hne.symm]
  unfold segment at hr
  linear_combination hr

end Erdos1045.Sine.Corner
