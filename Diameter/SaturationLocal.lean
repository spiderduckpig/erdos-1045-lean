module

public import Diameter.SaturationTheorems
public import Diameter.GraphOptimal

@[expose] public section

noncomputable section

open Filter Topology

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ}

/-- A segment towards any feasible injective configuration resolves all
collisions at once and keeps the diameter bound. -/
theorem Feasible.frequently_injective (hf : Feasible z) :
    ∃ᶠ w in 𝓝 z, Feasible w ∧ Function.Injective w := by
  obtain ⟨a,ha,hia⟩ := exists_feasible_injective n
  let w := fun (t : ℝ) i => (1-t) • z i + t • a i
  have h0 : w 0 = z := by funext i; simp [w]
  have hc : Continuous w := by unfold w; fun_prop
  have ht : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    rw [← h0]
    exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hfe : ∀ᶠ t in 𝓝[>] (0 : ℝ), Feasible (w t) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t h₀ h₁
    change 0 < t at h₀
    change t < 1 at h₁
    intro i j
    unfold w
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h₁.le),
      Real.norm_of_nonneg h₀.le]
    linarith [mul_le_mul_of_nonneg_left (hf i j) (sub_nonneg.mpr h₁.le),
      mul_le_mul_of_nonneg_left (ha i j) h₀.le]
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, w t i = w t j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : z i = z j
    · filter_upwards [self_mem_nhdsWithin] with t h₀
      change 0 < t at h₀
      intro h
      unfold w at h
      rw [he, add_right_inj] at h
      exact hia (sub_eq_zero.mp (by
        have hz : t • (a i - a j) = 0 := by rw [smul_sub, h, sub_self]
        exact (smul_eq_zero.mp hz).resolve_left h₀.ne'))
    · have hi := (continuous_apply i).continuousAt.tendsto.comp ht
      have hj := (continuous_apply j).continuousAt.tendsto.comp ht
      filter_upwards [(hi.sub hj).eventually_ne (sub_ne_zero.mpr he)] with t h
      exact fun ht' => (h (sub_eq_zero.mpr ht')).elim
  intro h
  obtain ⟨t,⟨hf',hi'⟩,hne⟩ := ((hfe.and hin).and (ht.eventually h)).exists
  exact hne ⟨hf',fun {i j} => hi' i j⟩

theorem Feasible.pos_of_localMax (hf : Feasible z)
    (hlocal : IsLocalMaxOn Δ {w : Fin n → ℂ | Feasible w} z) : 0 < Δ z := by
  have hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z := eventually_nhdsWithin_iff.mp hlocal
  obtain ⟨w,⟨hfw,hiw⟩,hm⟩ := (hf.frequently_injective.and_eventually hmax).exists
  exact (Δ_pos_iff.mpr hiw).trans_le (hm hfw)

/-- Every feasible local maximum is saturated, including when positivity
of the distance product has not been assumed. -/
theorem saturation_local (hn : 3 ≤ n) (hf : Feasible z)
    (hlocal : IsLocalMaxOn Δ {w : Fin n → ℂ | Feasible w} z) :
    (diameterEdges z).card = n ∧ (diameterGraph z).Connected ∧
    OddCycleWithLeaves (diameterGraph z) ∧
    ∃! μ, Equilibrium z μ ∧ ∀ i j, 0 < μ i j ↔ ‖z i - z j‖ = 2 :=
  saturation_classification hn hf (hf.pos_of_localMax hlocal) (eventually_nhdsWithin_iff.mp hlocal)

/-- Every maximizer has exactly one cycle, with all other vertices pendants.
Its unique equilibrium has positive weights precisely on the diameters. -/
theorem Optimal.saturation_theorem (hz : Optimal z) (hn : 3 ≤ n) :
    (diameterEdges z).card = n ∧ (diameterGraph z).Connected ∧
    OddCycleWithLeaves (diameterGraph z) ∧
    ∃! μ, Equilibrium z μ ∧ ∀ i j, 0 < μ i j ↔ ‖z i - z j‖ = 2 := by
  refine saturation_local hn hz.1 ?_
  change ∀ᶠ w in 𝓝[{w : Fin n → ℂ | Feasible w}] z, Δ w ≤ Δ z
  exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ => hz.maximal)

end Erdos1045
