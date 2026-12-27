module

public import Diameter.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset
open scoped Fin.NatCast

variable {n : ℕ}

/-- Reflect the offsets larger than a half turn. An exact half turn
contributes once to the full sum. -/
theorem sum_reflect_layers (f : ℕ → ℝ) (hf : ∀ k ∈ Ico 1 n, f (n - k) = f k) :
    (∑ k ∈ Ico 1 n, f k) =
      2 * ∑ k ∈ Icc 1 (n / 2), (if 2 * k = n then (1/2 : ℝ) else 1) * f k := by
  let g (k : ℕ) := if k ≤ n / 2 then (if 2 * k = n then (1/2 : ℝ) else 1) * f k else 0
  have he : ∀ k ∈ Ico 1 n, f k = g k + g (n - k) := by
    intro k hk
    have ⟨_, _⟩ := mem_Ico.mp hk
    dsimp only [g]
    rw [hf k hk]
    split_ifs <;> first | omega | ring
  have hr : (∑ k ∈ Ico 1 n, g (n - k)) = ∑ k ∈ Ico 1 n, g k := by
    have h := sum_Ico_reflect g 1 (Nat.le_succ n)
    rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at h
    exact h
  have hs : (Ico 1 n).filter (fun k => k ≤ n / 2) = Icc 1 (n / 2) := by
    ext k
    simp only [mem_filter, mem_Ico, mem_Icc]
    omega
  rw [sum_congr rfl he, sum_add_distrib, hr, ← two_mul, ← hs, sum_filter]

variable [NeZero n]

/-- Sum a function over all other sites by a nonzero cyclic offset. -/
theorem sum_other_by_offset (f : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ univ.erase i, f j) = ∑ k ∈ Ico 1 n, f (i + (k : Fin n)) := by
  have ht : (∑ k ∈ range n, f (i + (k : Fin n))) = ∑ j, f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Fin.cast_val_eq_self]
    exact Equiv.sum_comp (Equiv.addLeft i) f
  rw [sum_range_eq_add_Ico _ (NeZero.pos n), Nat.cast_zero, add_zero] at ht
  rw [sum_erase_eq_sub (mem_univ i), ← ht, add_sub_cancel_left]

/-- Count unordered chord layers for a symmetric statistic, starting
from the ordered off-diagonal sum. -/
theorem sum_ordered_eq_layers (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j ∈ univ.erase i, f i j) =
      2 * ∑ k ∈ Icc 1 (n / 2), (if 2 * k = n then (1/2 : ℝ) else 1) *
        ∑ i, f i (i + (k : Fin n)) := by
  simp_rw [sum_other_by_offset]
  rw [sum_comm]
  apply sum_reflect_layers
  intro k hk
  have hkn : k ≤ n := (mem_Ico.mp hk).2.le
  have hcast : ((n - k : ℕ) : Fin n) = -(k : Fin n) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.sub_add_cancel hkn, Fin.natCast_self]
  rw [hcast]
  refine Fintype.sum_equiv (Equiv.addRight (-(k : Fin n))) _ _ ?_
  intro i
  change f i (i + -(k : Fin n)) = f (i + -(k : Fin n)) (i + -(k : Fin n) + (k : Fin n))
  rw [neg_add_cancel_right, hf]

omit [NeZero n] in
theorem log_Δ {z : Fin n → ℂ} (hz : Function.Injective z) :
    Real.log (Δ z) = ∑ i, ∑ j ∈ univ.erase i, Real.log ‖z i - z j‖ := by
  have hn : ∀ i, ∀ j ∈ univ.erase i, ‖z i - z j‖ ≠ 0 := by
    intro i j hj
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne (mem_erase.mp hj).1.symm))
  unfold Δ
  rw [Real.log_prod (fun i _ => prod_ne_zero_iff.mpr (hn i))]
  exact sum_congr rfl fun i _ => Real.log_prod (hn i)

/-- Exact logarithmic comparison, including the even last layer. -/
theorem log_Δ_sub_eq_layers {z w : Fin n → ℂ} (hz : Function.Injective z)
    (hw : Function.Injective w) :
    Real.log (Δ z) - Real.log (Δ w) =
      2 * ∑ k ∈ Icc 1 (n / 2), (if 2 * k = n then (1/2 : ℝ) else 1) *
        ∑ i, Real.log (‖z (i + (k : Fin n)) - z i‖ / ‖w (i + (k : Fin n)) - w i‖) := by
  let f (i j : Fin n) := Real.log (‖z j - z i‖ / ‖w j - w i‖)
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    dsimp only [f]
    rw [norm_sub_rev (z j) (z i), norm_sub_rev (w j) (w i)]
  rw [← sum_ordered_eq_layers f hf, log_Δ hz, log_Δ hw, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hji := (mem_erase.mp hj).1
  dsimp only [f]
  rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne hji)))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hw.ne hji))),
    norm_sub_rev (z j) (z i), norm_sub_rev (w j) (w i)]

end Erdos1045.OddCase
