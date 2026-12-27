module

public import Diameter.Defs
public import Diameter.EvenFixed
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Diameter.BuildAfterProjectionNonlinear

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact.Cube

open Metric Set Filter
open scoped Topology ContDiff

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X × Q → Q} {t : X} {R : ℝ}

theorem invertible_sub (L : Q →L[ℝ] Q) (hL : ‖L‖ ≤ 1 / 2) :
    (ContinuousLinearMap.id ℝ Q - L).IsInvertible := by
  let A := ContinuousLinearMap.id ℝ Q - L
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x - L x = 0 at hx
    have hl := L.le_of_opNorm_le hL x
    rw [← sub_eq_zero.mp hx] at hl
    exact norm_le_zero_iff.mp (by linarith only [hl])
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, rfl⟩

theorem invertible_partial (hc : Cube R (fun y => F (t,y))) {x : Q} (hx : ‖x‖ < R)
    (hf : ContDiffAt ℝ 2 F (t,x)) :
    (fderiv ℝ (fun z : X × Q => z.2 - F z) (t,x) ∘L .inr ℝ X Q).IsInvertible := by
  let L := fderiv ℝ F (t,x) ∘L .inr ℝ X Q
  have hL : HasFDerivAt (fun y => F (t,y)) L x :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hbound : ‖L‖ ≤ 1 / 2 := by
    apply hL.le_of_lip' (by norm_num)
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with y hy
    exact hc.contract y (le_of_lt hy) x hx.le
  let H (z : X × Q) := z.2 - F z
  have hH : DifferentiableAt ℝ H (t,x) :=
    differentiableAt_snd.sub (hf.differentiableAt (by norm_num))
  have he : fderiv ℝ H (t,x) ∘L .inr ℝ X Q = ContinuousLinearMap.id ℝ Q - L :=
    (hH.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).unique
      ((hasFDerivAt_id x).sub hL)
  change (fderiv ℝ H (t,x) ∘L .inr ℝ X Q).IsInvertible
  rw [he]
  exact invertible_sub L hbound

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [NormedSpace ℝ X] in
/-- Local uniqueness near the graph extends to the whole ball at nearby parameters. -/
theorem uniform_graph [ProperSpace Q] (hc : Cube R (fun y => F (t,y)))
    (hf : ∀ y, ‖y‖ ≤ R → ContinuousAt F (t,y)) {x : Q} (hx : ‖x‖ ≤ R)
    (hex : x = F (t,x)) {g : X → Q}
    (hg : ∀ᶠ z in 𝓝 (t,x), z.2 = F z → g z.1 = z.2) :
    ∀ᶠ u in 𝓝 t, ∀ y, ‖y‖ ≤ R → y = F (u,y) → g u = y := by
  let S := {z : X × Q | z.2 = F z → g z.1 = z.2}
  have hs : {t} ×ˢ closedBall (0 : Q) R ⊆ interior S := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    change u = t at hu
    subst u
    have hb : ‖y‖ ≤ R := by simpa using hy
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : y = F (t,y)
    · have he' := hc.uniq hb hx he hex
      subst y
      exact hg
    · have hn : ∀ᶠ z in 𝓝 (t,y), z.2 - F z ≠ 0 :=
        (continuousAt_snd.sub (hf y hb)).eventually_ne (sub_ne_zero.mpr he)
      filter_upwards [hn] with z hz
      exact fun e => (hz (sub_eq_zero.mpr e)).elim
  obtain ⟨U,V,hU,_,htu,hbv,huv⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_closedBall _ _) isOpen_interior hs
  filter_upwards [hU.mem_nhds (htu (mem_singleton t))] with u hu
  intro y hy he
  have hm : (u,y) ∈ S := interior_subset (huv ⟨hu,hbv (by simpa using hy)⟩)
  exact hm he

/-- A contraction on one parameter slice gives a smooth selected branch on a
neighborhood. Smoothness is needed on that slice only, including its boundary. -/
theorem parametric [ProperSpace Q] [CompleteSpace X]
    (hc : Cube R (fun y => F (t,y))) (hf : ∀ y, ‖y‖ ≤ R → ContDiffAt ℝ 2 F (t,y)) :
    ContDiffAt ℝ 2 (fun u => root R (fun y => F (u,y))) t ∧
    ∀ᶠ u in 𝓝 t, root R (fun y => F (u,y)) = F (u,root R (fun y => F (u,y))) := by
  let x := root R (fun y => F (t,y))
  let H (z : X × Q) := z.2 - F z
  have hx : ‖x‖ < R := hc.bound
  have hex : x = F (t,x) := hc.eq
  have h0 : H (t,x) = 0 := sub_eq_zero.mpr hex
  have hH : ContDiffAt ℝ 2 H (t,x) := contDiffAt_snd.sub (hf x hx.le)
  have hi : (fderiv ℝ H (t,x) ∘L .inr ℝ X Q).IsInvertible :=
    hc.invertible_partial hx (hf x hx.le)
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let g := hH.implicitFunction hn hi
  have hg : ContDiffAt ℝ 2 g t := hH.contDiffAt_implicitFunction hn hi
  have hgt : g t = x := hH.implicitFunction_apply_self hn hi
  have hgm : ∀ᶠ u in 𝓝 t, ‖g u‖ < R :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (show ‖g t‖ < R by rw [hgt]; exact hx))
  have hge : ∀ᶠ u in 𝓝 t, g u = F (u,g u) := by
    filter_upwards [hH.eventually_apply_implicitFunction hn hi] with u hu
    exact sub_eq_zero.mp (hu.trans h0)
  have hgu : ∀ᶠ u in 𝓝 t, ∀ y, ‖y‖ ≤ R → y = F (u,y) → g u = y := by
    apply hc.uniform_graph (fun y hy => (hf y hy).continuousAt) hx.le hex
    filter_upwards [hH.eventually_apply_eq_iff_implicitFunction hn hi] with z hz
    exact fun he => hz.mp ((sub_eq_zero.mpr he).trans h0.symm)
  have he : (fun u => root R (fun y => F (u,y))) =ᶠ[𝓝 t] g := by
    filter_upwards [hgm, hge, hgu] with u hu he huni
    have hs := root_spec (R := R) (f := fun y => F (u,y)) ⟨g u, hu.le, he⟩
    exact (huni _ hs.1 hs.2).symm
  refine ⟨hg.congr_of_eventuallyEq he, ?_⟩
  filter_upwards [he, hge] with u hu heu
  change root R (fun y => F (u,y)) = g u at hu
  rw [hu]
  exact heu

end Erdos1045.EvenContact.Cube
