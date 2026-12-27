module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

noncomputable section

namespace Erdos1045

/-- Ordered product of pairwise distances. -/
noncomputable def Δ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖

/-- Maximum under the diameter bound. -/
noncomputable def M (n : ℕ) : ℝ :=
  sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d}

def Feasible {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∀ i j, ‖z i - z j‖ ≤ 2

def Optimal {n : ℕ} (z : Fin n → ℂ) : Prop :=
  Feasible z ∧ Δ z = M n

end Erdos1045
