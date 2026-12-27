module

public import Diameter.Defs
public import Diameter.RegularOptimal
public import Diameter.OddChecks
public import Diameter.RegularStrict

/-!
# Classification through order eleven

The splits of the first four layers leave a positive multiple of each
entropy term. The remaining fractions for orders seven, nine and eleven
are respectively 2/5, 7/100 and 1/20.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Perimeter OddCase
open scoped Real

section

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

theorem regular_prefix_seven {z : Fin 7 → ℂ} {R : ℝ} (hb : BoundaryOrder z)
    (hz : Function.Injective z) (hR : 0 < R) (hY : Y z R 1 = 0) :
    (∑ k ∈ Ico 1 (7 / 2), ∑ i, Real.log (X z R k i)) ≤
      -(2/5 : ℝ) * ∑ k ∈ Ico 1 (7 / 2), V z R k := by
  have hK := simple_of_checks 7 1 (1/2) 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ha := ratio_of_check 7 1 (1/2) (3/5) (by decide +kernel)
  have h₂ := Y_two_le (by decide) hb hz hR hY hK ha
  have hv₂ := V_nonneg hz hR (by decide : 0 < 2) (by decide)
  rw [show Ico 1 (7 / 2) = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide),
    sum_pair (by decide)]
  simp_rw [log_sum_eq]
  norm_num at h₂
  linarith only [h₂, hv₂, hY]

theorem regular_prefix_nine {z : Fin 9 → ℂ} {R : ℝ} (hb : BoundaryOrder z)
    (hz : Function.Injective z) (hR : 0 < R) (hY : Y z R 1 = 0) :
    (∑ k ∈ Ico 1 (9 / 2), ∑ i, Real.log (X z R k i)) ≤
      -(7/100 : ℝ) * ∑ k ∈ Ico 1 (9 / 2), V z R k := by
  have hK := simple_of_checks 9 1 (3/10) (7/5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL := simple_of_checks 9 2 (96/100) (585/1000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ha := ratio_of_check 9 1 (3/10) (32/100) (by decide +kernel)
  have hc := thirdCosts_of_checks 9 (3/10) (96/100) (32/100) (61/100) (23/100)
    (by decide +kernel) (by decide +kernel)
  have h₂ := Y_two_le (by decide) hb hz hR hY hK ha
  have h₃ := third_layer (by decide) hb hz hR hY hK hL h₂ hc
  have hv₂ := V_nonneg hz hR (by decide : 0 < 2) (by decide)
  have hv₃ := V_nonneg hz hR (by decide : 0 < 3) (by decide)
  rw [show Ico 1 (9 / 2) = ({1, 2, 3} : Finset ℕ) by decide]
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    sum_pair (by decide : (2 : ℕ) ≠ 3), log_sum_eq]
  norm_num at h₂ h₃
  linarith only [h₂, h₃, hv₂, hv₃, hY]

theorem regular_prefix_eleven {z : Fin 11 → ℂ} {R : ℝ} (hb : BoundaryOrder z)
    (hz : Function.Injective z) (hR : 0 < R) (hY : Y z R 1 = 0) :
    (∑ k ∈ Ico 1 (11 / 2), ∑ i, Real.log (X z R k i)) ≤
      -(1/20 : ℝ) * ∑ k ∈ Ico 1 (11 / 2), V z R k := by
  have hK := simple_of_checks 11 1 (215/1000) (169/100) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL := simple_of_checks 11 2 (66/100) (82/100) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ha := ratio_of_check 11 1 (215/1000) (225/1000) (by decide +kernel)
  have hb' := ratio_of_check 11 2 (66/100) (79/100) (by decide +kernel)
  have hc := thirdCosts_of_checks 11 (215/1000) (66/100) (225/1000) (41/100) (16/100)
    (by decide +kernel) (by decide +kernel)
  have h₂ := Y_two_le (by decide) hb hz hR hY hK ha
  have h₃ := third_layer (by decide) hb hz hR hY hK hL h₂ hc
  have h₄ := double_layer hb hz hR (by decide : 0 < 2) (by decide) hL hb'
  have hv₁ := V_nonneg hz hR (by decide : 0 < 1) (by decide)
  have hv₃ := V_nonneg hz hR (by decide : 0 < 3) (by decide)
  have hv₄ := V_nonneg hz hR (by decide : 0 < 4) (by decide)
  rw [show Ico 1 (11 / 2) = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    sum_pair (by decide : (3 : ℕ) ≠ 4), log_sum_eq]
  norm_num at h₂ h₃ h₄
  linarith only [h₂, h₃, h₄, hv₁, hv₃, hv₄, hY]

end

/-- Unconditional classification of all maximizing odd polygons through order eleven. -/
theorem optimal_iff_oddRegular_le_eleven {n : ℕ} {z : Fin n → ℂ}
    (hn : 3 ≤ n) (hn' : n ≤ 11) (ho : Odd n) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  let : NeZero n := ⟨by omega⟩
  apply optimal_iff_oddRegular_of_prefix_entropy hn ho
  intro h7 w R hb hw hR hY
  have := Nat.odd_iff.mp ho
  rcases (show n = 7 ∨ n = 9 ∨ n = 11 by omega) with rfl | rfl | rfl
  · exact ⟨_, by norm_num, regular_prefix_seven hb hw hR hY⟩
  · exact ⟨_, by norm_num, regular_prefix_nine hb hw hR hY⟩
  · exact ⟨_, by norm_num, regular_prefix_eleven hb hw hR hY⟩

/-- Beyond eleven a perimeter certificate of coefficient at most one gives the same classification. -/
theorem optimal_iff_oddRegular_of_certified {n : ℕ} {z : Fin n → ℂ}
    (hn : 3 ≤ n) (ho : Odd n)
    (h : 13 ≤ n → ∃ r : ℝ, r ≤ 1 ∧ Certified n r) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  by_cases hsmall : n ≤ 11
  · exact optimal_iff_oddRegular_le_eleven hn hsmall ho
  have h13 : 13 ≤ n := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨r, hr, hc⟩ := h h13
  let : NeZero n := ⟨by omega⟩
  apply optimal_iff_oddRegular_of_entropy hn ho
  intro _ w R hb hw hR hY
  exact Perimeter.exists_positive_entropy hb hw hR hY hc hr

end Erdos1045
