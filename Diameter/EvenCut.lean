module

public import Diameter.Defs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterSecantWinner16

/-!
# Moving a block of sites

A complex affine motion that preserves all contact differences is feasible near zero.
Unless it is a translation of the whole configuration, two sites collide for some
complex parameter. Hence the holomorphic product of differences is nonconstant, and
the maximum modulus principle supplies arbitrarily small improving motions.
-/

@[expose] public section

open Filter Topology

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ}

/-- A nonconstant entire function cannot attain a local maximum of its modulus. -/
private theorem frequently_norm_gt_of_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hpos : 0 < ‖f 0‖) {a : ℂ} (ha : f a = 0) :
    ∃ᶠ t in 𝓝 (0 : ℂ), ‖f 0‖ < ‖f t‖ := by
  intro h
  have hmax : IsLocalMax (norm ∘ f) 0 := h.mono fun _ ht => le_of_not_gt ht
  have han : AnalyticOnNhd ℂ f Set.univ := fun t _ => hf.analyticAt t
  have hconst : f = fun _ => f 0 :=
    han.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 0)
      (Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hf) hmax)
  have : f 0 = 0 := (congrFun hconst a).symm.trans ha
  exact hpos.ne (by rw [this, norm_zero])

/-- Every nonconstant velocity field constant across diameter pairs yields arbitrarily
small strict improvements by multiplying all velocities by one complex number. -/
theorem frequently_improvement_of_velocity (hz : Feasible z) (hpos : 0 < Δ z)
    (v : Fin n → ℂ) (hv : ∃ i j, v i ≠ v j)
    (hfixed : ∀ i j, ‖z i - z j‖ = 2 → v i = v j) :
    ∃ᶠ t in 𝓝 (0 : ℂ), Feasible (fun i => z i + t * v i) ∧
      Δ z < Δ (fun i => z i + t * v i) := by
  let w (t : ℂ) (i : Fin n) := z i + t * v i
  have hw : w 0 = z := by funext i; simp [w]
  have hfeas : ∀ᶠ t in 𝓝 (0 : ℂ), Feasible (w t) := by
    unfold Feasible
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases (hz i j).lt_or_eq with hlt | heq
    · have hc : ContinuousAt (fun t => ‖w t i - w t j‖) 0 := by unfold w; fun_prop
      have h0 : ‖w 0 i - w 0 j‖ < 2 := by rw [hw]; exact hlt
      exact (hc.eventually (gt_mem_nhds h0)).mono fun _ h => le_of_lt h
    · exact Eventually.of_forall fun t => by
        simp only [w, hfixed i j heq, add_sub_add_right_eq_sub, heq, le_refl]
  let p (t : ℂ) := ∏ i, ∏ j ∈ Finset.univ.erase i, (w t i - w t j)
  have hp : Differentiable ℂ p := by unfold p w; fun_prop
  have hnorm (t : ℂ) : ‖p t‖ = Δ (w t) := by simp only [p, Δ, Complex.norm_prod]
  have hp0 : ‖p 0‖ = Δ z := by rw [hnorm, hw]
  obtain ⟨i, j, hij⟩ := hv
  let a := (z j - z i) / (v i - v j)
  have ha : a * (v i - v j) = z j - z i := div_mul_cancel₀ _ (sub_ne_zero.mpr hij)
  have hcoll : p a = 0 := by
    have hji : j ≠ i := fun h => hij (congrArg v h.symm)
    unfold p
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    calc
      w a i - w a j = z i - z j + a * (v i - v j) := by unfold w; ring
      _ = 0 := by rw [ha]; ring
  have hgt := frequently_norm_gt_of_zero hp (by rwa [hp0]) hcoll
  exact hfeas.and_frequently (hgt.mono fun t ht => by rwa [hp0, hnorm] at ht)

/-- If no diameter pair crosses a nontrivial cut, moving one side of the cut gives
strictly better configurations in every neighborhood. -/
theorem frequently_improvement_of_cut (hz : Feasible z) (hpos : 0 < Δ z)
    (s : Set (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (hcut : ∀ i ∈ s, ∀ j ∉ s, ‖z i - z j‖ < 2) :
    ∃ᶠ w in 𝓝 z, Feasible w ∧ Δ z < Δ w := by
  classical
  let v : Fin n → ℂ := fun i => if i ∈ s then 1 else 0
  have hv : ∃ i j, v i ≠ v j := by
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    exact ⟨i, j, by simp [v, hi, show j ∉ s from hj]⟩
  have hfixed : ∀ i j, ‖z i - z j‖ = 2 → v i = v j := by
    intro i j heq
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp [v, hi, hj]
    · exact ((hcut i hi j hj).ne heq).elim
    · exact ((hcut j hj i hi).ne ((norm_sub_rev _ _).trans heq)).elim
    · simp [v, hi, hj]
  have hw : Tendsto (fun t : ℂ => fun i => z i + t * v i) (𝓝 0) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (fun t : ℂ => z i + t * v i) := by fun_prop
    simpa only [zero_mul, add_zero] using hc.tendsto 0
  exact hw.frequently (frequently_improvement_of_velocity hz hpos v hv hfixed)

/-- A feasible configuration with a disconnected diameter graph and positive product
has a strict improvement. -/
theorem exists_improvement_of_cut (hz : Feasible z) (hpos : 0 < Δ z)
    (s : Set (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (hcut : ∀ i ∈ s, ∀ j ∉ s, ‖z i - z j‖ < 2) :
    ∃ w : Fin n → ℂ, Feasible w ∧ Δ z < Δ w :=
  (frequently_improvement_of_cut hz hpos s hs ht hcut).exists

end Erdos1045
