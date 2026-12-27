module

public import Diameter.Defs
public import Diameter.OddGridCheck

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase.Grid

open Finset Perimeter Real

def coeff (n : ℕ) : ℝ := (numer n : ℝ) / denom n
def beta (w k : ℕ) : ℝ := (mass w k : ℝ) / D
def price (n j : ℕ) : ℝ := (quoteNum n j : ℝ) / D

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by unfold coeff; positivity
theorem beta_nonneg (w k : ℕ) : 0 ≤ beta w k := by unfold beta; positivity
theorem price_nonneg (n j : ℕ) : 0 ≤ price n j := by unfold price; positivity

variable {n w j k : ℕ}

theorem Bounds.lower (h : Bounds n w j) : (sl w j : ℝ) / D ≤ sin (angle n j) :=
  (div_le_iff₀ D_pos_real).mpr h.sin_lo

theorem Bounds.upper (h : Bounds n w j) : sin (angle n j) ≤ (su w j : ℝ) / D :=
  (le_div_iff₀ D_pos_real).mpr h.sin_hi

theorem Bounds.cos_upper (h : Bounds n w j) : cos (angle n j) ≤ (cu w j : ℝ) / D :=
  (le_div_iff₀ D_pos_real).mpr h.cos_hi

theorem Bounds.sin_nonneg (h : Bounds n w j) : 0 ≤ sin (angle n j) :=
  (by positivity : (0 : ℝ) ≤ (sl w j : ℝ) / D).trans h.lower

theorem Bounds.cos_nonneg (h : Bounds n w j) : 0 ≤ cos (angle n j) := by
  have h' := le_trans (Nat.cast_nonneg (α := ℝ) _) h.cos_lo
  exact nonneg_of_mul_nonneg_left h' D_pos_real

theorem Z_lower (h : ∀ i ∈ Icc 1 (n / 4), Bounds n w i) (hk : k ≤ n / 4) :
    (Z w k : ℝ) / (D : ℝ) ^ 2 ≤ splitZ n k := by
  rw [Z, span_eq, Nat.cast_sum, Finset.sum_div, splitZ]
  refine sum_le_sum fun j hj => ?_
  have := mem_Ico.mp hj
  have hu := h j (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hv := h (k-j) (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [Nat.cast_mul, sq, ← div_mul_div_comm]
  exact mul_le_mul hu.lower hv.lower (by positivity) hu.sin_nonneg

theorem span_next (a b : ℕ) (f : ℕ → ℕ) :
    span (a+1) f (b+1) = ∑ k ∈ Ioc a b, f k := by
  rw [span_eq, show Ico (a+1) (b+1) = Ioc a b by ext; simp only [mem_Ico, mem_Ioc]; omega]

theorem U_upper (h : ∀ i ∈ Icc 1 (n / 4), Bounds n w i) (j : ℕ) :
    prefixU n (n/4) (beta w) j ≤ (U n w j : ℝ) / (D : ℝ) ^ 3 := by
  rw [U, span_next, Nat.cast_sum, Finset.sum_div, prefixU]
  refine sum_le_sum fun k hk => ?_
  have := mem_Ioc.mp hk
  have hl := h (k-j) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hm := mul_le_mul_of_nonneg_left hl.upper (beta_nonneg w k)
  refine (mul_le_mul hm hl.cos_upper hl.cos_nonneg
    (mul_nonneg (beta_nonneg w k) (by positivity))).trans_eq ?_
  simp only [Nat.cast_mul, beta]
  ring

theorem T_upper (h : ∀ i ∈ Icc 1 (n / 4), Bounds n w i) (j : ℕ) :
    (∑ k ∈ Ioc j (n/4), beta w k * sin (angle n (k-j)) ^ 2 * price n (k-j)) ≤
      (T n w j : ℝ) / (D : ℝ) ^ 4 := by
  rw [T, span_next, Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  have := mem_Ioc.mp hk
  have hl := h (k-j) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.sin_nonneg hl.upper 2)
    (beta_nonneg w k)
  refine (mul_le_mul_of_nonneg_right hm (price_nonneg n (k-j))).trans_eq ?_
  simp only [Nat.cast_mul, Nat.cast_pow, beta, price]
  ring

end Erdos1045.OddCase.Grid
