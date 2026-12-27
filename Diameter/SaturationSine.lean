module

public import Diameter.SaturationSineSites
public import Diameter.SaturationLocal

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Thrackle Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

namespace Sine

/-- A full contact set has a chart with any specified nonleaf as the
center of block zero. -/
theorem chart_at (hf : Feasible z) (hi : Function.Injective z)
    (hfull : (diameterEdges z).card = n) {a : Fin n} (ha : a ∈ core (diameterGraph z)) :
    ∃ d : Chart z, d.ccw 0 = a ∧ d.h = (core (diameterGraph z)).card ∧
      d.P 1 = (z a - d.origin) / d.scale := by
  obtain ⟨σ,ho⟩ := exists_boundaryOrder hf hi (diameter_partner_of_full hf hi hfull)
  let τ := (Equiv.addLeft (σ.symm a)).trans σ
  have h0 : τ 0 = a := by simp [τ]
  have hb : BoundaryOrder (z ∘ τ) := ho.rotate _
  have ht := diameterGraph_thrackle (hf.comp_perm τ) (hi.comp τ.injective) hb
  have he := (diameterEdges_card_comp_perm z τ).trans hfull
  obtain ⟨o⟩ := ht.contactOrder he (diameter_partner_of_full (hf.comp_perm τ) (hi.comp τ.injective) he)
  have hc : (0 : Fin n) ∈ core (diameterGraph (z ∘ τ)) := by
    rwa [core_comp_perm,h0]
  obtain ⟨b⟩ := exists_runs o ht he hc
  have hcard : (core (diameterGraph (z ∘ τ))).card = (core (diameterGraph z)).card := by
    refine card_equiv τ (fun i => core_comp_perm z τ i)
  refine ⟨Runs.chart τ hf hb b,h0,b.h_core.trans hcard,?_⟩
  change b.vertex 1 = (z a - (z ∘ τ) (moving o 0)) / vec o 0
  have hh := (b.following 0 (by have := b.h_min; omega)).1
  have hs : o.source 0 = 0 := by simpa only [o.start_zero] using o.source_start 0
  have hst : stays o 0 := b.first
  rw [Runs.vertex,hh,b.J_zero,Nat.cast_zero,center,ite_eq_left hst,hs,normalized,
    Function.comp_apply,h0]

theorem exists_chart (hf : Feasible z) (hi : Function.Injective z)
    (hfull : (diameterEdges z).card = n) : Nonempty (Chart z) := by
  obtain ⟨σ,ho⟩ := exists_boundaryOrder hf hi (diameter_partner_of_full hf hi hfull)
  have ht := diameterGraph_thrackle (hf.comp_perm σ) (hi.comp σ.injective) ho
  have he := (diameterEdges_card_comp_perm z σ).trans hfull
  obtain ⟨a,ha⟩ := ht.core_nonempty he (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨d,_⟩ := chart_at hf hi hfull ((core_comp_perm z σ a).mp ha)
  exact ⟨d⟩

end Sine

theorem Optimal.sine_chart (hz : Optimal z) (hn : 3 ≤ n) : Nonempty (Sine.Chart z) :=
  Sine.exists_chart hz.1 hz.injective (hz.diameterEdges_card_any hn)

theorem Optimal.sine_chart_at (hz : Optimal z) (hn : 3 ≤ n)
    {a : Fin n} (ha : a ∈ core (diameterGraph z)) :
    ∃ d : Sine.Chart z, d.ccw 0 = a ∧ d.h = (core (diameterGraph z)).card ∧
      d.P 1 = (z a - d.origin) / d.scale :=
  Sine.chart_at hz.1 hz.injective (hz.diameterEdges_card_any hn) ha

theorem sine_chart_local (hn : 3 ≤ n) (hf : Feasible z)
    (hlocal : IsLocalMaxOn Δ {w : Fin n → ℂ | Feasible w} z) :
    Nonempty (Sine.Chart z) :=
  Sine.exists_chart hf (Δ_pos_iff.mp (hf.pos_of_localMax hlocal)) (saturation_local hn hf hlocal).1

end Erdos1045
