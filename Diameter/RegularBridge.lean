module

public import Diameter.Defs
public import Diameter.RegularSmall
public import Diameter.RegularLimit

/-!
# Equality for a comparison at the diameter-normalized regular radius

A separate positive loss on each layer suffices. The coefficients may
depend on the configuration, and need not be uniform in the order.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Perimeter OddCase Filter Topology
open scoped Real

variable {n : ℕ} {z : Fin n → ℂ}

section

variable [NeZero n]

/-- Pass from a separate price for each entropy loss to a common coefficient. -/
theorem exists_entropy_margin {R : ℝ} {a : ℕ → ℝ} (hn : 2 ≤ n)
    (hz : Function.Injective z) (hR : 0 < R) (ha : ∀ k ∈ layers n, 0 < a k)
    (he : (∑ k ∈ layers n, weight n k * ∑ i, Real.log (X z R k i)) ≤
      -∑ k ∈ layers n, a k * V z R k) :
    ∃ ε : ℝ, 0 < ε ∧
      (∑ k ∈ layers n, weight n k * ∑ i, Real.log (X z R k i)) ≤
        -ε * ∑ k ∈ layers n, weight n k * V z R k := by
  have hne : (layers n).Nonempty := ⟨1, mem_layers.mpr ⟨by decide, by omega⟩⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image (layers n) (fun k => a k / weight n k) hne
  refine ⟨_, div_pos (ha j hj) (weight_pos n j), he.trans ?_⟩
  rw [neg_mul, mul_sum]
  apply neg_le_neg
  refine sum_le_sum fun k hk => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (weight_pos n k)).mp (hmin k hk))
    (V_nonneg hz hR (mem_layers.mp hk).1 (mem_layers.mp hk).2)

/-- A strict entropy estimate at the fixed regular radius implies that all
maximizers are regular. -/
theorem optimal_iff_oddRegular_of_fixed_entropy (hn : 3 ≤ n) (ho : Odd n)
    (h : 13 ≤ n → ∀ w : Fin n → ℂ, BoundaryOrder w → Function.Injective w → Feasible w →
      ∃ ε : ℝ, 0 < ε ∧
        (∑ k ∈ layers n, weight n k *
          ∑ i, Real.log (X w (Real.cos (π / (2 * n)))⁻¹ k i)) ≤
        -ε * ∑ k ∈ layers n, weight n k * V w (Real.cos (π / (2 * n)))⁻¹ k) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  by_cases hsmall : n ≤ 11
  · exact optimal_iff_oddRegular_le_eleven hn hsmall ho
  have h13 : 13 ≤ n := by have := Nat.odd_iff.mp ho; omega
  apply optimal_iff_oddRegular_of_distances hn ho
  intro w hb hw
  obtain ⟨ε, hε, he⟩ := h h13 w hb hw.injective hw.1
  have hR := inv_pos.mpr (regular_cos_pos (n := n) (by omega))
  exact hw.oddRegular_distances_of_entropy hn ho hR le_rfl hε he

end

/-- Recover the exact value from the equality classification. -/
theorem odd_value_of_classification (hn : 3 ≤ n)
    (h : ∀ w : Fin n → ℂ, Optimal w ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, w i = u * oddRegular n (σ i) + v) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n := by
  have ho : Optimal (oddRegular n) :=
    (h _).mpr ⟨1, 0, Equiv.refl _, norm_one, fun i => by simp⟩
  exact ho.2.symm.trans (Δ_oddRegular hn)

/-- No small-order exact values are needed to deduce the asymptotic formula. -/
theorem odd_limit_of_eventual_odd (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → Odd n →
      M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n) :
    Tendsto (fun k : ℕ => M (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1)) atTop
      (𝓝 (Real.exp (π ^ 2 / 8))) := by
  apply tendsto_oddRegular.congr'
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  rw [h (2 * k + 1) (by omega) ⟨k, rfl⟩, Δ_oddRegular (by omega)]

end Erdos1045
