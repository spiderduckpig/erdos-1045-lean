/-
Definitions and problem statements adapted from the Formal Conjectures project.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# The planar distance product at diameter two

Each unordered pair contributes the square of its distance. The general
value is specified by a finite algebraic construction. In the odd case
the equality configurations are regular polygons. The last statement
bounds a common field containing the coordinates of one maximizer.
-/

@[expose] public section
noncomputable section
namespace Erdos1045

open Filter
open scoped Topology Real

/-- Ordered product of pairwise distances. -/
noncomputable def Δ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖

/-- Maximum under the diameter bound. -/
noncomputable def M (n : ℕ) : ℝ :=
  sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d}

/-- Every pair of sites is at distance at most two. -/
def Feasible {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∀ i j, ‖z i - z j‖ ≤ 2

/-- Feasibility and attainment of the global supremum. -/
def Optimal {n : ℕ} (z : Fin n → ℂ) : Prop :=
  Feasible z ∧ Δ z = M n

/-- The value obtained by eliminating polynomial variables and filtering
real roots as described in METHOD.md. The solution supplies the construction.
It must attain the upper bound for every size, including zero. -/
def erdos_1045.answer (n : ℕ) : ℝ := by sorry

/-- The prescribed value is the supremum for every size. -/
theorem erdos_1045 (n : ℕ) : M n = erdos_1045.answer n := by
  sorry

/-- Some feasible configuration realizes the value. -/
theorem answer_attained (n : ℕ) :
    ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = erdos_1045.answer n := by
  sorry

/-- The value bounds every feasible configuration. -/
theorem answer_upper {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i j, ‖z i - z j‖ ≤ 2) :
    Δ z ≤ erdos_1045.answer n := by
  sorry

/-- Closed formula for odd sizes at least three. -/
theorem erdos_1045.variants.odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n := by
  sorry

/-- A primitive root of unity for a positive order. -/
def regularRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- The regular polygon with circumradius one, listed counterclockwise. -/
def regular (n : ℕ) (i : Fin n) : ℂ := regularRoot n ^ i.val

/-- The regular polygon scaled to diameter two for odd orders at least three. -/
def oddRegular (n : ℕ) (i : Fin n) : ℂ :=
  ((Real.cos (Real.pi / (2 * n)))⁻¹ : ℝ) * regular n i

/-- For odd sizes at least three, equality characterizes the scaled regular polygon. -/
theorem optimal_iff_oddRegular {n : ℕ} {z : Fin n → ℂ} (hn : 3 ≤ n) (hodd : Odd n) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  sorry

/-- The normalized maximum tends to exp (π² / 8) through odd sizes. -/
theorem erdos_1045.variants.odd_limit :
    Tendsto (fun k : ℕ => M (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1))
      atTop (𝓝 (Real.exp (π ^ 2 / 8))) := by
  sorry

/-- Degree parameter of the squared constraint penalties. -/
def Penalty.D (n : ℕ) : ℕ := max 3 (2 * (n * (n - 1)) - 1)

open Penalty

/-- One real number field of bounded degree contains the maximum, both coordinates
of each site in one maximizing tuple and all its squared distances. -/
theorem exists_optimal_numberField (n : ℕ) :
    ∃ (z : Fin n → ℂ) (K : IntermediateField ℚ ℝ),
      Optimal z ∧ FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ D n ^ (2 * n + 1) ∧
      M n ∈ K ∧ (∀ i, (z i).re ∈ K ∧ (z i).im ∈ K) ∧
      ∀ i j, ‖z i - z j‖ ^ 2 ∈ K := by
  sorry

end Erdos1045
