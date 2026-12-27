module

public import Diameter.ProjectionEntropy
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
import Diameter.BuildAfterConeUniform

/-!
# Symmetric sums of multipliers on the cyclic grid

The tail bounds here use only telescoping logarithms and the reciprocal
difference at half-integers.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Real Finset

variable {n a m : ℕ}

theorem sum_val (n : ℕ) [NeZero n] (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ l : ZMod n, f l.val) = ∑ l ∈ Ico 1 n, f l := by
  have he (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  change (∑ i : Fin n, f (ZMod.finEquiv n i).val) = _
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range f n, sum_range_eq_add_Ico _ (NeZero.pos n), hf, zero_add]

theorem reflect_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ Ico 1 n, f (n-l)) = ∑ l ∈ Ico 1 n, f l := by
  have h := sum_Ico_reflect f 1 (Nat.le_succ n)
  rw [show n+1-n = 1 by omega, show n+1-1 = n by omega] at h
  exact h

theorem sum_pairs_le [NeZero n] (f g : ℕ → ℝ) (hf : f 0 = 0)
    (hfg : ∀ l ∈ Ico 1 n, f l ≤ g l + g (n-l)) :
    (∑ l : ZMod n, f l.val) ≤ 2 * ∑ l ∈ Ico 1 n, g l := by
  rw [sum_val n f hf]
  refine (sum_le_sum hfg).trans_eq ?_
  rw [sum_add_distrib, reflect_sum, two_mul]

theorem inv_sum_log (ha : 0 < a) (ham : a ≤ m) :
    ∑ i ∈ Ioc a m, 1/(i:ℝ) ≤ log m - log a := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    have h := log_le_sub_one_of_pos (div_pos hp (show 0 < (m:ℝ)+1 by positivity))
    rw [log_div hp.ne' (by positivity), show (m:ℝ)/((m:ℝ)+1)-1 =
      -(1/((m:ℝ)+1)) by field_simp; ring] at h
    rw [sum_Ioc_succ_top hm, Nat.cast_succ]
    linarith

theorem inv_sq_sum (_ha : 0 < a) (ham : a ≤ m) :
    ∑ i ∈ Ioc a m, (1/(i:ℝ))^2 ≤ 1/((a:ℝ)+1/2) := by
  suffices h : (∑ i ∈ Ioc a m, (1/(i:ℝ))^2) + 1/((m:ℝ)+1/2) ≤
      1/((a:ℝ)+1/2) by linarith [show 0 < 1/((m:ℝ)+1/2) by positivity]
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm, Nat.cast_succ]
    have hh : (1/((m:ℝ)+1))^2 + 1/((m:ℝ)+1+1/2) ≤ 1/((m:ℝ)+1/2) := by
      field_simp
      linarith
    linarith

theorem inv_sq_from_two (hm : 4 ≤ m) :
    ∑ i ∈ Ioc 1 m, (1/(i:ℝ))^2 ≤ 0.646 := by
  rw [← sum_Ioc_consecutive _ (by decide : 1 ≤ 4) hm]
  have h := inv_sq_sum (by decide : 0 < 4) hm
  norm_num [sum_Ioc_succ_top] at h ⊢
  linarith

theorem inv_tail_cone (hn : 128 ≤ n) :
    ∑ i ∈ Ioc 4 n, 1/(i:ℝ) ≤ 3.43 * n / 128 := by
  have hn' : 128 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp (show (0:ℝ) < 2^7 by positivity))
  rw [log_div hp.ne' (by norm_num), log_pow] at h
  have hh := inv_sum_log (by decide : 0 < 8) (show 8 ≤ n by omega)
  rw [show ((8:ℕ):ℝ) = 2^3 by norm_num, log_pow] at hh
  rw [← sum_Ioc_consecutive _ (by decide : 4 ≤ 8) (by omega : 8 ≤ n)]
  norm_num [sum_Ioc_succ_top] at h hh ⊢
  linarith only [h,hh,hn',log_two_lt_d9]

theorem inv_sum_large (hn : 10000 ≤ n) :
    ∑ i ∈ Ioc 0 n, 1/(i:ℝ) ≤ 10.25 * n / 10000 := by
  have hn' : 10000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp (show (0:ℝ) < 2^13 by positivity))
  rw [log_div hp.ne' (by norm_num), log_pow] at h
  have hh := inv_sum_log (by decide : 0 < 1) (show 1 ≤ n by omega)
  rw [← sum_Ioc_consecutive _ (by decide : 0 ≤ 1) (by omega : 1 ≤ n)]
  norm_num at h hh ⊢
  linarith only [h,hh,hn',log_two_lt_d9]

end Erdos1045.Projection
