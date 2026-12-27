module

public import Diameter.Defs
public import Diameter.PerimeterSlots0
public import Diameter.PerimeterSlots1
public import Diameter.PerimeterSlots2
public import Mathlib.Tactic.IntervalCases

/-!
# Combining the short chord cost intervals

The first eleven rows use the order-dependent bound j/n ≤ j/256.
All later rows have zero initial contribution and share a single bound.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

open Finset

theorem early_sum_to (j b : ℕ) :
    (∑ k ∈ Ioc j b, mass j k * 0.215 * earlyPrice j k) = early j b := by
  induction b with
  | zero => simp [early]
  | succ b ih =>
    rw [early]
    split
    next h =>
      have hi : Ioc j (b+1) = insert (b+1) (Ioc j b) := by
        ext k
        simp only [mem_Ioc, mem_insert]
        omega
      rw [hi, sum_insert (by simp), ih, add_comm]
    next h =>
      rw [← ih, Ioc_eq_empty_of_le (by omega : b+1 ≤ j),
        Ioc_eq_empty_of_le (by omega : b ≤ j), add_zero]

theorem early_sum (j : ℕ) :
    (∑ k ∈ Ioc j 12, mass j k * 0.215 * earlyPrice j k) = early j 12 :=
  early_sum_to j 12

theorem slots_dispatch {n j : ℕ} (hn : 256 ≤ n) (hj : 0 < j) (hj' : j ≤ n/4) :
    scale ((j:ℝ)/n) * unitCost j ((j:ℝ)/n) + charge ((j:ℝ)/n) ≤ budget j := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hx : 0 ≤ (j : ℝ) / n := by positivity
  rw [← le_sub_iff_add_le, ← sub_nonneg]
  by_cases h : j ≤ 11
  · have hh : (j : ℝ) / n ≤ j / (256 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hn'
    interval_cases j
    · exact slot1 hx (by norm_num at hh ⊢; exact hh)
    · exact slot2 hx (by norm_num at hh ⊢; exact hh)
    · exact slot3 hx (by norm_num at hh ⊢; exact hh)
    · exact slot4 hx (by norm_num at hh ⊢; exact hh)
    · exact slot5 hx (by norm_num at hh ⊢; exact hh)
    · exact slot6 hx (by norm_num at hh ⊢; exact hh)
    · exact slot7 hx (by norm_num at hh ⊢; exact hh)
    · exact slot8 hx (by norm_num at hh ⊢; exact hh)
    · exact slot9 hx (by norm_num at hh ⊢; exact hh)
    · exact slot10 hx (by norm_num at hh ⊢; exact hh)
    · exact slot11 hx (by norm_num at hh ⊢; exact hh)
  have hs : (j : ℝ) / n ≤ 1/4 := by
    rw [div_le_div_iff₀ hpos (by norm_num), one_mul]
    exact_mod_cast (show j*4 ≤ n by omega)
  have he : early j 12 = 0 := by rw [← early_sum, Ioc_eq_empty_of_le (by omega), sum_empty]
  rw [unitCost, he, add_zero, start, ite_eq_right h, sub_zero,
    budget, ite_eq_right (by omega : j ≠ 1)]
  exact slot12 hx hs

end Erdos1045.Perimeter.Uniform
