module

public import Diameter.Defs
public import Diameter.ConvexOptimal
public import Diameter.OddScale

/-!
# Diameter maxima at odd orders

The final chord layer is bounded by the diameter itself. The remaining
layers only need a nonpositive log sum at the equal-perimeter radius.
For orders three and five the latter follows from the edge normalization.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Perimeter
open scoped Real

namespace OddCase

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R : ℝ}

theorem prefix_le_of_le_five (hn : 3 ≤ n) (hn' : n ≤ 5)
    (hz : Function.Injective z) (hR : 0 < R) (hY : Y z R 1 = 0) :
    (∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z R k i)) ≤ 0 := by
  rcases (show n / 2 = 1 ∨ n / 2 = 2 by omega) with h | h
  · simp [h]
  · rw [h, show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton]
    exact log_X_first_le (by omega) hz hR hY

theorem Δ_le_oddRegular_of_le_five (hn : 3 ≤ n) (hn' : n ≤ 5) (hodd : Odd n)
    (ho : BoundaryOrder z) (hz : Function.Injective z) (hf : Feasible z) :
    Δ z ≤ Δ (oddRegular n) := by
  have hn2 : 2 ≤ n := by omega
  have hR := sideRadius_pos hn2 hz
  exact Δ_le_oddRegular_of_prefix hn hodd hz hf hR (sideRadius_le hn2 ho hf)
    (prefix_le_of_le_five hn hn' hz hR (Y_sideRadius hn2 hz))

/-- A truncated layer inequality at radius R suffices. The last diameter
layer is charged separately, and the radius is chosen after relabeling. -/
theorem odd_of_prefix_bound (hn : 3 ≤ n) (hodd : Odd n)
    (h : 7 ≤ n → ∀ (z : Fin n → ℂ) (R : ℝ), BoundaryOrder z → Function.Injective z →
      0 < R → Y z R 1 = 0 →
      (∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z R k i)) ≤ 0) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n := by
  refine le_antisymm ?_ (oddRegular_le_M hn hodd)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨z, hz, ho⟩ := exists_optimal_boundaryOrder n hn2
  rw [← Δ_oddRegular hn, ← hz.2]
  by_cases hsmall : n ≤ 5
  · exact Δ_le_oddRegular_of_le_five hn hsmall hodd ho hz.injective hz.1
  have hR := sideRadius_pos hn2 hz.injective
  have h7 : 7 ≤ n := by have := Nat.odd_iff.mp hodd; omega
  exact Δ_le_oddRegular_of_prefix hn hodd hz.injective hz.1 hR (sideRadius_le hn2 ho hz.1)
    (h h7 z _ ho hz.injective hR (Y_sideRadius hn2 hz.injective))

/-- The full untruncated layer comparison also gives the value. -/
theorem odd_of_layer_bound (hn : 3 ≤ n) (hodd : Odd n)
    (h : 7 ≤ n → ∀ (z : Fin n → ℂ) (R : ℝ), BoundaryOrder z → Function.Injective z →
      0 < R → Y z R 1 = 0 →
      (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i)) ≤ 0) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n := by
  refine le_antisymm ?_ (oddRegular_le_M hn hodd)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨z, hz, ho⟩ := exists_optimal_boundaryOrder n hn2
  rw [← Δ_oddRegular hn, ← hz.2]
  by_cases hsmall : n ≤ 5
  · exact Δ_le_oddRegular_of_le_five hn hsmall hodd ho hz.injective hz.1
  have hR := sideRadius_pos hn2 hz.injective
  have h7 : 7 ≤ n := by have := Nat.odd_iff.mp hodd; omega
  exact Δ_le_oddRegular_of_log hn hz.injective hR (sideRadius_le hn2 ho hz.1)
    (h h7 z _ ho hz.injective hR (Y_sideRadius hn2 hz.injective))

end OddCase

theorem erdos_1045.variants.odd_le_five (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5)
    (hodd : Odd n) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n := by
  let : NeZero n := ⟨by omega⟩
  exact OddCase.odd_of_prefix_bound hn hodd (fun h => by omega)

theorem M_five :
    M 5 = Real.cos (π / (2 * 5)) ^ (-((5 : ℝ) * (5 - 1))) * (5 : ℝ) ^ (5 : ℕ) := by
  simpa using erdos_1045.variants.odd_le_five 5 (by decide) le_rfl (by decide)

end Erdos1045
