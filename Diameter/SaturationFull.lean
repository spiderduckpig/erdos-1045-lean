module

public import Diameter.SaturationStress
public import Diameter.GraphCircle
public import Diameter.GraphRelabel

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ} {μ ν : Fin n → Fin n → ℝ}

open Saturation

/-- An ordered positive local maximum has all possible diameter contacts and
each of their logarithmic multipliers is strictly positive. -/
theorem saturation_ordered (hn : 3 ≤ n) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) (ho : BoundaryOrder z)
    (h : Equilibrium z μ) :
    (diameterEdges z).card = n ∧ ∀ i j, (diameterGraph z).Adj i j → 0 < μ i j := by
  by_contra hfail
  have hi := Δ_pos_iff.mp hpos
  have hd := defect_of_failure hn hf hpos hmax h ho hfail
  rw [defect_eq hi h, sub_nonpos] at hd
  have hp := diameter_partner (by omega : 2 ≤ n) hf hpos hmax
  have ha := h.plane_of_energy_le hn hf hi ho hp (radii z) hd
  have hc := diameterGraph_connected (by omega : 0 < n) (diameter_cut hf hpos hmax)
  exact hfail (h.full_of_plane hn hf hi ho hc
    (fun _ _ he hb => h.bridge_pos hf hpos hmax he hb) ha)

theorem Optimal.diameterEdges_card (hz : Optimal z) (hn : 3 ≤ n) (ho : BoundaryOrder z) :
    (diameterEdges z).card = n := by
  obtain ⟨μ,h⟩ := hz.exists_equilibrium (by omega)
  exact (saturation_ordered hn hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal) ho h).1

theorem Optimal.contact_positive (hz : Optimal z) (hn : 3 ≤ n) (ho : BoundaryOrder z)
    (h : Equilibrium z μ) {i j : Fin n} (he : ‖z i - z j‖ = 2) : 0 < μ i j :=
  (saturation_ordered hn hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal) ho h).2 i j he

theorem Equilibrium.comp_perm (h : Equilibrium z μ) (σ : Equiv.Perm (Fin n)) :
    Equilibrium (z ∘ σ) (fun i j => μ (σ i) (σ j)) where
  symm i j := h.symm _ _
  nonneg i j := h.nonneg _ _
  support i j := h.support _ _
  balance i := by
    rw [← h.balance (σ i)]
    exact Equiv.sum_comp σ (fun j => ((1 - μ (σ i) j : ℝ) : ℂ) / (z (σ i) - z j))

theorem local_max_comp_perm (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    (σ : Equiv.Perm (Fin n)) : ∀ᶠ w in 𝓝 (z ∘ σ), Feasible w → Δ w ≤ Δ (z ∘ σ) := by
  have ht : Tendsto (fun w : Fin n → ℂ => w ∘ σ.symm) (𝓝 (z ∘ σ)) (𝓝 z) := by
    have hc : Continuous (fun w : Fin n → ℂ => w ∘ σ.symm) :=
      continuous_pi fun i => continuous_apply (σ.symm i)
    simpa [Function.comp_def] using (hc.continuousAt (x := z ∘ σ)).tendsto
  filter_upwards [ht.eventually hmax] with w hw
  intro hf
  simpa only [Δ_comp_perm] using hw (hf.comp_perm σ.symm)

/-- Saturation of a positive local maximum in any labeling. -/
theorem saturation (hn : 3 ≤ n) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) (h : Equilibrium z μ) :
    (diameterEdges z).card = n ∧ ∀ i j, (diameterGraph z).Adj i j → 0 < μ i j := by
  obtain ⟨σ, ho⟩ := exists_boundaryOrder_of_local (by omega) hf hpos hmax
  obtain ⟨hc,hp⟩ := saturation_ordered hn (hf.comp_perm σ)
    (by rw [Δ_comp_perm]; exact hpos) (local_max_comp_perm hmax σ) ho (h.comp_perm σ)
  rw [diameterEdges_card_comp_perm] at hc
  refine ⟨hc, fun i j hij => ?_⟩
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := σ.surjective j
  exact hp a b hij

theorem Optimal.diameterEdges_card_any (hz : Optimal z) (hn : 3 ≤ n) :
    (diameterEdges z).card = n := by
  obtain ⟨μ,h⟩ := hz.exists_equilibrium (by omega)
  exact (saturation hn hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal) h).1

theorem Optimal.contact_positive_any (hz : Optimal z) (hn : 3 ≤ n)
    (h : Equilibrium z μ) {i j : Fin n} (he : ‖z i - z j‖ = 2) : 0 < μ i j :=
  (saturation hn hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal) h).2 i j he

end Erdos1045
