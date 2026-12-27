module

public import Diameter.SaturationEquilibrium

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- Support in a disk bounds each individual projected inverse distance. -/
theorem Saturation.diameter_ratio (hf : Feasible z) (hi : Function.Injective z)
    {i j : Fin n} (hd : ‖z i - z j‖ = 2) {k : Fin n} (hk : k ≠ i) :
    1 ≤ 2 * ((z i - z j) / (z i - z k)).re := by
  let w := (z i - z j) / (z i - z k)
  have hw : ‖1 - w‖ ≤ ‖w‖ := by
    have hn := sub_ne_zero.mpr (hi.ne hk.symm)
    dsimp [w]
    rw [← div_self hn, ← sub_div, sub_sub_sub_cancel_left, norm_div, norm_div, hd]
    exact div_le_div_of_nonneg_right (hf j k) (norm_nonneg _)
  have he := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm, Complex.normSq_one, one_mul,
    Complex.conj_re] at he
  change 1 ≤ 2 * w.re
  linarith

/-- Projecting force balance in any complex direction. -/
theorem Equilibrium.project (h : Equilibrium z μ) (i : Fin n) (D : ℂ) :
    (∑ k, (D / (z i - z k)).re) = ∑ k, μ i k * (D / (z i - z k)).re := by
  have he := congrArg (fun w : ℂ => (D * w).re) (h.balance i)
  have hm (k : Fin n) :
      (D * (((1 - μ i k : ℝ) : ℂ) / (z i - z k))).re =
        (D / (z i - z k)).re - μ i k * (D / (z i - z k)).re := by
    rw [← mul_div_assoc, mul_comm D, mul_div_assoc]
    simp [sub_mul]
  simp only [mul_sum, mul_zero, Complex.re_sum, Complex.zero_re, hm, sum_sub_distrib] at he
  exact sub_eq_zero.mp he

/-- Each vertex with a diameter partner carries at least half the order in
multiplier mass. The partner contributes an extra half over the disk bound. -/
theorem Equilibrium.row_lower (h : Equilibrium z μ) (hf : Feasible z)
    (hi : Function.Injective z) {i j : Fin n} (hd : ‖z i - z j‖ = 2) :
    (n : ℝ) ≤ 2 * ∑ k, μ i k := by
  let D := z i - z j
  have hij : i ≠ j := by rintro rfl; simp at hd
  have hu (k : Fin n) : μ i k * (D / (z i - z k)).re ≤ μ i k := by
    by_cases he : ‖z i - z k‖ = 2
    · apply mul_le_of_le_one_right (h.nonneg i k)
      refine (Complex.re_le_norm _).trans ?_
      dsimp [D]
      rw [norm_div, hd, he, div_self two_ne_zero]
    · rw [h.support _ _ he, zero_mul]
  have hl (k : Fin n) : 1 - (if k = i then 1 else 0) + (if k = j then 1 else 0) ≤
      2 * (D / (z i - z k)).re := by
    by_cases hk : k = i
    · subst k; simp [hij]
    by_cases hk' : k = j
    · subst k
      norm_num [D, hij.symm, div_self (sub_ne_zero.mpr (hi.ne hij))]
    simpa only [ite_eq_right hk, ite_eq_right hk', sub_zero, add_zero] using
      Saturation.diameter_ratio hf hi hd hk
  have he := sum_le_sum (s := univ) (fun k _ => hl k)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h.project] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun k _ => hu k) zero_le_two)
  simpa using he'

theorem Equilibrium.positive_partner (h : Equilibrium z μ) (hf : Feasible z)
    (hi : Function.Injective z) {i j : Fin n} (hd : ‖z i - z j‖ = 2) :
    ∃ k, 0 < μ i k := by
  by_contra! he
  have ht := h.row_lower hf hi hd
  have hz : (∑ k, μ i k) ≤ 0 := sum_nonpos fun k _ => he k
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  linarith

theorem Optimal.positive_partner (hz : Optimal z) (hn : 2 ≤ n) (h : Equilibrium z μ)
    (i : Fin n) : ∃ k, 0 < μ i k := by
  obtain ⟨j, hj⟩ := hz.diameter_partner hn i
  exact h.positive_partner hz.1 hz.injective hj

end Erdos1045
