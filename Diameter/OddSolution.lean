module

public import Diameter.Defs
public import Diameter.OddBounds
public import Diameter.PerimeterUniform

/-!
# The ordered distance product at odd orders

A regular polygon scaled to diameter two attains the maximum. The
classification includes an arbitrary permutation of the labelled sites.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open OddCase Filter
open scoped Real Topology

theorem OddCase.quarter_prices {n : ℕ} (hn : 257 ≤ n) : QuarterPrices n 1.5 := by
  let : NeZero n := ⟨by omega⟩
  exact QuarterPrices.of_uniform (by norm_num) (Perimeter.uniform_prefix (by omega))

/-- The value of the maximum for all odd orders. -/
theorem erdos_1045.variants.odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n :=
  erdos_1045.variants.odd_of_quarter n hn hodd quarter_prices

theorem oddRegular_optimal {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Optimal (oddRegular n) :=
  oddRegular_optimal_of_upper hn hodd (erdos_1045.variants.odd n hn hodd).le

/-- All equality cases at odd orders, allowing translations, rotations and relabeling. -/
theorem optimal_iff_oddRegular {n : ℕ} {z : Fin n → ℂ} (hn : 3 ≤ n) (hodd : Odd n) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v :=
  optimal_iff_oddRegular_of_quarter hn hodd quarter_prices

/-- The normalized maximum along the odd subsequence. -/
theorem erdos_1045.variants.odd_limit :
    Tendsto (fun k : ℕ => M (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1))
      atTop (𝓝 (Real.exp (π ^ 2 / 8))) :=
  odd_limit_of_eventual_odd 3 erdos_1045.variants.odd

end Erdos1045
