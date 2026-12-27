module

public import Diameter.Defs
public import Diameter.ConvexOptimal
public import Diameter.RegularPrefix

/-!
# Uniqueness of odd regular maximizers

The entropy comparison can be used either on every layer, or with the
last layer omitted. At orders three and five the latter comparison follows
from the edge normalization alone.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Perimeter OddCase
open scoped Real

variable {n : ℕ} {z : Fin n → ℂ}

/-- Equality of all distances after boundary ordering suffices for a full
classification under Euclidean motions and permutations. -/
theorem optimal_iff_oddRegular_of_distances (hn : 3 ≤ n) (ho : Odd n)
    (h : ∀ w : Fin n → ℂ, BoundaryOrder w → Optimal w →
      ∀ i j, ‖w i - w j‖ = ‖oddRegular n i - oddRegular n j‖) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  have hn' : 2 ≤ n := by omega
  constructor
  · intro hz
    obtain ⟨τ, hb, hw⟩ := hz.exists_boundaryOrder hn'
    obtain ⟨u, v, σ, hu, he⟩ := oddRegular_rigid hn (h _ hb hw)
    refine ⟨u, v, τ.symm.trans σ, hu, fun i => ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] using he (τ.symm i)
  · rintro ⟨u, v, σ, hu, he⟩
    obtain ⟨w, hw, hb⟩ := exists_optimal_boundaryOrder n hn'
    have hreg : Optimal (oddRegular n) :=
      ⟨oddRegular_feasible hn ho, (Δ_congr (h w hb hw)).symm.trans hw.2⟩
    rw [funext he]
    exact ((hreg.comp_perm σ).mul hu).add v

variable [NeZero n]

private theorem oddRegular_distances_small (hn : 3 ≤ n) (ho : Odd n) (hn' : n ≤ 5)
    (hb : BoundaryOrder z) (hz : Optimal z) :
    ∀ i j, ‖z i - z j‖ = ‖oddRegular n i - oddRegular n j‖ := by
  have hn2 : 2 ≤ n := by omega
  have hp := sideRadius_pos hn2 hz.injective
  refine hz.oddRegular_distances_of_prefix_entropy hn ho hp
    (sideRadius_le hn2 hb hz.1) (ε := 1) zero_lt_one ?_
  rcases (show n / 2 = 1 ∨ n / 2 = 2 by omega) with h | h
  · simp [h]
  · rw [h, show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, sum_singleton,
      log_sum_eq, Y_sideRadius hn2 hz.injective, zero_sub, neg_one_mul]

/-- The final chord layer can be left out of the entropy hypothesis. -/
theorem optimal_iff_oddRegular_of_prefix_entropy (hn : 3 ≤ n) (ho : Odd n)
    (h : 7 ≤ n → ∀ (w : Fin n → ℂ) (R : ℝ), BoundaryOrder w → Function.Injective w →
      0 < R → Y w R 1 = 0 → ∃ ε : ℝ, 0 < ε ∧
        (∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X w R k i)) ≤
          -ε * ∑ k ∈ Ico 1 (n / 2), V w R k) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  apply optimal_iff_oddRegular_of_distances hn ho
  intro w hb hw
  by_cases hsmall : n ≤ 5
  · exact oddRegular_distances_small hn ho hsmall hb hw
  have hn2 : 2 ≤ n := by omega
  have h7 : 7 ≤ n := by have := Nat.odd_iff.mp ho; omega
  have hp := sideRadius_pos hn2 hw.injective
  obtain ⟨ε, hε, he⟩ := h h7 w _ hb hw.injective hp (Y_sideRadius hn2 hw.injective)
  exact hw.oddRegular_distances_of_prefix_entropy hn ho hp (sideRadius_le hn2 hb hw.1) hε he

/-- A positive coefficient in the full layer comparison gives uniqueness. -/
theorem optimal_iff_oddRegular_of_entropy (hn : 3 ≤ n) (ho : Odd n)
    (h : 7 ≤ n → ∀ (w : Fin n → ℂ) (R : ℝ), BoundaryOrder w → Function.Injective w →
      0 < R → Y w R 1 = 0 → ∃ ε : ℝ, 0 < ε ∧
        (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X w R k i)) ≤
          -ε * ∑ k ∈ Icc 1 (n / 2), weight n k * V w R k) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  apply optimal_iff_oddRegular_of_distances hn ho
  intro w hb hw
  by_cases hsmall : n ≤ 5
  · exact oddRegular_distances_small hn ho hsmall hb hw
  have hn2 : 2 ≤ n := by omega
  have h7 : 7 ≤ n := by have := Nat.odd_iff.mp ho; omega
  have hp := sideRadius_pos hn2 hw.injective
  obtain ⟨ε, hε, he⟩ := h h7 w _ hb hw.injective hp (Y_sideRadius hn2 hw.injective)
  exact hw.oddRegular_distances_of_entropy hn ho hp (sideRadius_le hn2 hb hw.1) hε he

omit [NeZero n] in
/-- Unconditional classification for triangles and pentagons. -/
theorem optimal_iff_oddRegular_le_five (hn : 3 ≤ n) (hn' : n ≤ 5) (ho : Odd n) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  let : NeZero n := ⟨by omega⟩
  exact optimal_iff_oddRegular_of_prefix_entropy hn ho (fun h => by omega)

/-- The regular pentagon is the unique maximizing shape. -/
theorem optimal_five_iff {z : Fin 5 → ℂ} :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin 5)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular 5 (σ i) + v :=
  optimal_iff_oddRegular_le_five (by decide) le_rfl (by decide)

end Erdos1045
