module

public import Diameter.Defs
public import Diameter.BoxGreen
public import Diameter.BoxFourier
public import Mathlib.Algebra.BigOperators.Intervals
import Diameter.BuildAfterBoxPhase

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

variable {m : ℕ}

theorem b_mul_m (hm : 0 < m) : b m * m = π :=
  div_mul_cancel₀ _ (by exact_mod_cast hm.ne')

theorem b_eq (m : ℕ) : b m = 2 * a m := by
  unfold b a
  push_cast
  ring

theorem wave_eq (m l j : ℕ) : wave (2 * m) l j = (l : ℝ) * (b m * j) := by
  unfold wave angle b
  push_cast
  ring

theorem reflect_cos (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    cos (b m * (↑(m - j) : ℝ)) = -cos (b m * j) := by
  rw [Nat.cast_sub hj, mul_sub, b_mul_m hm, cos_pi_sub]

theorem reflect_sin (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    sin (b m * (↑(m - j) : ℝ)) = sin (b m * j) := by
  rw [Nat.cast_sub hj, mul_sub, b_mul_m hm, sin_pi_sub]

theorem reflect_kernel (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    kernel (2 * m) (↑(m - j) : ℤ) = -kernel (2 * m) j := by
  rw [Nat.cast_sub hj, sub_eq_neg_add, kernel_antiperiodic hm, kernel_neg]

theorem quarter_cos (hm : 0 < m) (he : Even m) : cos (b m * (↑(m / 2) : ℝ)) = 0 := by
  have h := reflect_cos hm (show m / 2 ≤ m by omega)
  rw [Nat.even_iff] at he
  rw [show m - m / 2 = m / 2 by omega] at h
  linarith

theorem quarter_kernel (hm : 0 < m) (he : Even m) : kernel (2 * m) (↑(m / 2) : ℤ) = 0 := by
  have h := reflect_kernel hm (show m / 2 ≤ m by omega)
  rw [Nat.even_iff] at he
  rw [show m - m / 2 = m / 2 by omega] at h
  linarith

theorem split_quarter (hm : 0 < m) (g : ℕ → ℝ) :
    ∑ j ∈ range m, g j = g 0 + (∑ j ∈ Icc 1 (h m), (g j + g (m - j))) +
      if Even m then g (m / 2) else 0 := by
  let lo := Icc 1 (h m)
  let hi := Icc (m - h m) (m - 1)
  have hhi : ∑ j ∈ hi, g j = ∑ j ∈ lo, g (m - j) := by
    refine sum_bij' (fun j _ => m - j) (fun j _ => m - j) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro j hj
      simp only [lo, hi, mem_Icc, h] at *
      first | omega | congr 1; omega
  have hd : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    simp only [lo, hi, mem_Icc, h]
    omega
  have hz : 0 ∉ lo ∪ hi := by simp only [lo, hi, mem_union, mem_Icc, h]; omega
  have hu : g 0 + (∑ j ∈ Icc 1 (h m), (g j + g (m - j))) =
      ∑ j ∈ insert 0 (lo ∪ hi), g j := by
    rw [sum_insert hz, sum_union hd, hhi, sum_add_distrib]
  rw [hu]
  split
  next he =>
    rw [Nat.even_iff] at he
    have hm' : m / 2 ∉ insert 0 (lo ∪ hi) := by
      simp only [mem_insert, mem_union, lo, hi, mem_Icc, h]
      omega
    have heq : range m = insert (m / 2) (insert 0 (lo ∪ hi)) := by
      ext j
      simp only [mem_range, mem_insert, mem_union, lo, hi, mem_Icc, h]
      omega
    rw [heq, sum_insert hm', add_comm]
  next he =>
    rw [Nat.even_iff] at he
    have heq : range m = insert 0 (lo ∪ hi) := by
      ext j
      simp only [mem_range, mem_insert, mem_union, lo, hi, mem_Icc, h]
      omega
    rw [heq, add_zero]

theorem sum_quarter (hm : 0 < m) (g : ℕ → ℝ) (hp : ∀ j, g (m + j) = g j)
    (hr : ∀ j, j ≤ m → g (m - j) = g j) (he : Even m → g (m / 2) = 0) :
    (∑ j : Fin (2 * m), g j.val) = 4 * (g 0 / 2 + ∑ j ∈ Icc 1 (h m), g j) := by
  have hh : ∑ j ∈ range m, g j = g 0 + 2 * ∑ j ∈ Icc 1 (h m), g j := by
    rw [split_quarter hm, show (if Even m then g (m / 2) else 0) = 0 by
      split; exact he ‹_›; rfl, add_zero, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_Icc, h] at hj
    rw [hr j (by omega), two_mul]
  rw [← sum_range g, two_mul m, sum_range_add]
  simp only [hp, hh]
  ring

end Erdos1045.Box.Green
