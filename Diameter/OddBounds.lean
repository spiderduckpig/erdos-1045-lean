module

public import Diameter.Defs
public import Diameter.OddFinite
public import Diameter.FourierFinite
public import Diameter.ProjectionMiddle

@[expose] public section

noncomputable section

namespace Erdos1045

open OddCase Perimeter Spectral Finset
open scoped Real Topology

namespace OddCase

theorem short_finite {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 256) (ho : Odd n) :
    ShortCertified n := by
  let : NeZero n := ⟨by omega⟩
  exact (odd_prices hn hu ho).short (spectrum_odd hn hu ho)

/-- Up to and including order 256 every price test is discharged.
At higher orders only the uniform real price certificate is required. -/
theorem short_of_quarter {n : ℕ} (hn : 13 ≤ n) (ho : Odd n)
    (h : 257 ≤ n → QuarterPrices n 1.5) : ShortCertified n := by
  let : NeZero n := ⟨by omega⟩
  by_cases hu : n ≤ 256
  · exact short_finite hn hu ho
  exact (h (by omega)).short (Projection.Bridge.spectrum_zero_mid (by omega))

end OddCase

theorem optimal_iff_oddRegular_of_quarter {n : ℕ} {z : Fin n → ℂ}
    (hn : 3 ≤ n) (ho : Odd n) (h : 257 ≤ n → QuarterPrices n 1.5) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v :=
  optimal_iff_oddRegular_of_short hn ho fun h₁₃ ↦ short_of_quarter h₁₃ ho h

theorem erdos_1045.variants.odd_of_quarter (n : ℕ) (hn : 3 ≤ n) (ho : Odd n)
    (h : 257 ≤ n → QuarterPrices n 1.5) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n :=
  erdos_1045.variants.odd_of_short n hn ho fun h₁₃ ↦ short_of_quarter h₁₃ ho h

theorem optimal_iff_oddRegular_le_256 {n : ℕ} {z : Fin n → ℂ}
    (hn : 3 ≤ n) (hu : n ≤ 256) (ho : Odd n) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v :=
  optimal_iff_oddRegular_of_quarter hn ho fun h ↦ by omega

theorem erdos_1045.variants.odd_le_256 (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ 256) (ho : Odd n) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n :=
  erdos_1045.variants.odd_of_quarter n hn ho fun h ↦ by omega

theorem erdos_1045.variants.odd_limit_of_quarter
    (h : ∀ n : ℕ, 257 ≤ n → Odd n → QuarterPrices n 1.5) :
    Filter.Tendsto (fun k : ℕ => M (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1))
      Filter.atTop (𝓝 (Real.exp (π ^ 2 / 8))) :=
  odd_limit_of_eventual_odd 257 fun n hn ho ↦
    erdos_1045.variants.odd_of_quarter n (by omega) ho fun _ ↦ h n hn ho

end Erdos1045
