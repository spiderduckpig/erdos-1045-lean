module

public import Diameter.Base
public import Mathlib.Tactic.FinCases
import Diameter.BuildAfterFrozenRoot

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset

variable {n : ℕ} {z : Fin n → ℂ}

theorem Feasible.of_equidistant (h : ∀ i j, i ≠ j → ‖z i - z j‖ = 2) :
    Feasible z := by
  intro i j
  by_cases hij : i = j
  · simp [hij]
  · exact (h i j hij).le

theorem M_eq_two_pow_of_equidistant (h : ∀ i j, i ≠ j → ‖z i - z j‖ = 2) :
    M n = 2 ^ (n * (n - 1)) := by
  refine le_antisymm (M_le_two_pow n) ?_
  rw [← Δ_eq_pow_of_equidistant h]
  exact Δ_le_M (Feasible.of_equidistant h)

theorem Δ_lt_pow_of_dist_lt {r : ℝ} (hr : 0 < r) (h : ∀ i j, ‖z i - z j‖ ≤ r)
    {i j : Fin n} (hij : i ≠ j) (hlt : ‖z i - z j‖ < r) :
    Δ z < r ^ (n * (n - 1)) := by
  rcases (Δ_nonneg z).eq_or_lt with he | hp
  · rw [← he]
    exact pow_pos hr _
  have hpos : ∀ i : Fin n, ∀ j ∈ univ.erase i, 0 < ‖z i - z j‖ :=
    fun _ _ hj => norm_pos_iff.mpr (sub_ne_zero.mpr
      ((Δ_pos_iff.mp hp).ne (Ne.symm (mem_erase.mp hj).1)))
  rw [← prod_offDiag_const]
  refine prod_lt_prod₀ (fun k _ => prod_pos (hpos k))
    (fun k _ => prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => h k l))
    ⟨i, mem_univ i, ?_⟩
  exact prod_lt_prod₀ (hpos i) (fun l _ => h i l)
    ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ j⟩, hlt⟩

theorem Feasible.Δ_eq_two_pow_iff (hz : Feasible z) :
    Δ z = 2 ^ (n * (n - 1)) ↔ ∀ i j, i ≠ j → ‖z i - z j‖ = 2 := by
  refine ⟨fun he i j hij => (hz i j).eq_of_not_lt ?_, Δ_eq_pow_of_equidistant⟩
  exact fun hlt => (Δ_lt_pow_of_dist_lt zero_lt_two hz hij hlt).ne he

/-- Two vertices at ±1 and a third at height √3. -/
def baseTriangle (i : Fin 3) : ℂ :=
  if i = 0 then -1 else if i = 1 then 1 else (Real.sqrt 3 : ℂ) * Complex.I

theorem baseTriangle_equidistant (i j : Fin 3) (hij : i ≠ j) :
    ‖baseTriangle i - baseTriangle j‖ = 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim
          | norm_num [baseTriangle, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Restrict a labeled equilateral triangle to any subset of the required size. -/
theorem M_eq_two_pow_of_le_three (hn : n ≤ 3) : M n = 2 ^ (n * (n - 1)) := by
  apply M_eq_two_pow_of_equidistant (z := fun i => baseTriangle (Fin.castLE hn i))
  intro i j hij
  exact baseTriangle_equidistant _ _ fun h => hij (Fin.ext (congrArg (fun k : Fin 3 => k.val) h))

theorem optimal_iff_of_le_three (hn : n ≤ 3) :
    Optimal z ↔ ∀ i j, i ≠ j → ‖z i - z j‖ = 2 := by
  constructor
  · rintro ⟨hf, hm⟩
    exact hf.Δ_eq_two_pow_iff.mp (hm.trans (M_eq_two_pow_of_le_three hn))
  · intro h
    exact ⟨Feasible.of_equidistant h,
      (Δ_eq_pow_of_equidistant h).trans (M_eq_two_pow_of_le_three hn).symm⟩

theorem M_zero : M 0 = 1 := by
  norm_num [M_eq_two_pow_of_le_three (by decide : 0 ≤ 3)]

theorem M_one : M 1 = 1 := by
  norm_num [M_eq_two_pow_of_le_three (by decide : 1 ≤ 3)]

theorem M_two : M 2 = 4 := by
  norm_num [M_eq_two_pow_of_le_three (by decide : 2 ≤ 3)]

theorem M_three : M 3 = 64 := by
  norm_num [M_eq_two_pow_of_le_three (by decide : 3 ≤ 3)]

end Erdos1045
