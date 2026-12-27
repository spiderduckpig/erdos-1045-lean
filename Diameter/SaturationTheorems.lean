module

public import Diameter.SaturationFull
import Diameter.BuildAfterSaturationSineSites

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ} {μ ν : Fin n → Fin n → ℝ}

namespace Saturation

theorem pair_sum_perm (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f (σ i) (σ j)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ j, f (σ i) j := sum_congr rfl fun i _ => Equiv.sum_comp σ (f (σ i))
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, f i j)

theorem plane_comp_perm (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ) (y : Fin n → ℝ) :
    Plane (z ∘ σ) (y ∘ σ) ↔ Plane z y := by
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,c,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact h j
  · rintro ⟨a,b,c,h⟩
    exact ⟨a,b,c,fun i => h (σ i)⟩

end Saturation

open Saturation

/-- The stress inequality and its full equality case in any labeling.
It suffices to have equilibrium and one diameter partner per site. -/
theorem Equilibrium.stress (h : Equilibrium z μ) (hn : 3 ≤ n)
    (hf : Feasible z) (hi : Function.Injective z)
    (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2) (y : Fin n → ℝ) :
    (∑ i, ∑ j, force μ i j * (y i - y j) ^ 2) ≤
        (∑ i, ∑ j, inverseSquare z i j * (y i - y j) ^ 2) ∧
    ((∑ i, ∑ j, force μ i j * (y i - y j) ^ 2) =
        (∑ i, ∑ j, inverseSquare z i j * (y i - y j) ^ 2) ↔ Plane z y) := by
  obtain ⟨σ,ho⟩ := exists_boundaryOrder hf hi hp
  have hp' (i) : ∃ j, ‖(z ∘ σ) i - (z ∘ σ) j‖ = 2 := by
    obtain ⟨j,hj⟩ := hp (σ i)
    obtain ⟨k,rfl⟩ := σ.surjective j
    exact ⟨k,hj⟩
  have he := (h.comp_perm σ).stress_ordered hn (hf.comp_perm σ) (hi.comp σ.injective) ho hp' (y ∘ σ)
  rw [plane_comp_perm] at he
  rw [← pair_sum_perm σ (fun i j => force μ i j * (y i - y j) ^ 2),
    ← pair_sum_perm σ (fun i j => inverseSquare z i j * (y i - y j) ^ 2)]
  exact he

theorem Equilibrium.unique_local (h : Equilibrium z μ) (h' : Equilibrium z ν) (hn : 2 ≤ n)
    (hf : Feasible z) (hpos : 0 < Δ z) (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) :
    μ = ν := by
  obtain ⟨σ,ho⟩ := exists_boundaryOrder_of_local hn hf hpos hmax
  have hf' := hf.comp_perm σ
  have hp' : 0 < Δ (z ∘ σ) := by rw [Δ_comp_perm]; exact hpos
  have hc := diameterGraph_connected (by omega : 0 < n)
    (diameter_cut hf' hp' (local_max_comp_perm hmax σ))
  have hi' := Δ_pos_iff.mp hp'
  have hr := ratesOnto hf' hi' (diameterGraph_thrackle hf' hi' ho) hc
  have he := (h.comp_perm σ).unique_of_ratesOnto (h'.comp_perm σ) hr
  funext i j
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := σ.surjective j
  exact congrFun (congrFun he a) b

theorem Optimal.existsUnique_equilibrium (hz : Optimal z) (hn : 2 ≤ n) :
    ∃! μ, Equilibrium z μ := by
  obtain ⟨μ,h⟩ := hz.exists_equilibrium hn
  exact ⟨μ,h,fun _ h' => h'.unique_local h hn hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal)⟩

end Erdos1045
