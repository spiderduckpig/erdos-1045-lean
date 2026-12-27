module

public import Diameter.Convex
public import Diameter.Base
public import Diameter.Saturation

@[expose] public section

noncomputable section

namespace Erdos1045

open Filter Topology

variable {n : ℕ} {z : Fin n → ℂ}

theorem exists_boundaryOrder_of_local (hn : 2 ≤ n) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) :
    ∃ σ : Equiv.Perm (Fin n), BoundaryOrder (z ∘ σ) :=
  exists_boundaryOrder hf (Δ_pos_iff.mp hpos) (diameter_partner hn hf hpos hmax)

/-- Every global optimum can be relabeled in positive boundary order. -/
theorem Optimal.exists_boundaryOrder (hz : Optimal z) (hn : 2 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), BoundaryOrder (z ∘ σ) ∧ Optimal (z ∘ σ) := by
  obtain ⟨σ, hs⟩ := exists_boundaryOrder_of_local hn hz.1 hz.Δ_pos
    (Eventually.of_forall fun _ hw => hz.maximal hw)
  exact ⟨σ, hs, hz.comp_perm σ⟩

theorem exists_optimal_boundaryOrder (n : ℕ) (hn : 2 ≤ n) :
    ∃ z : Fin n → ℂ, Optimal z ∧ BoundaryOrder z := by
  obtain ⟨z, hz⟩ := exists_optimal n
  obtain ⟨σ, hs, hopt⟩ := hz.exists_boundaryOrder hn
  exact ⟨_, hopt, hs⟩

theorem BoundaryOrder.orient_ne (ho : BoundaryOrder z) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orient (z i) (z j) (z k) ≠ 0 := by
  by_cases h : i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j
  · exact (ho.of_cyclic h).ne'
  · rw [orient_swap, neg_ne_zero]
    exact (ho.of_cyclic (i := i) (j := k) (k := j) (by omega)).ne'

theorem Optimal.orient_ne (hz : Optimal z) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orient (z i) (z j) (z k) ≠ 0 := by
  obtain ⟨σ, ho, _⟩ := hz.exists_boundaryOrder (by omega)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    ho.orient_ne (σ.symm.injective.ne hij) (σ.symm.injective.ne hjk) (σ.symm.injective.ne hik)

end Erdos1045
