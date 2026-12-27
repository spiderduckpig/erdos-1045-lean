module

public import Diameter.Defs
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section

open Filter Topology

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ}

/-- Near a given configuration it suffices to check the active constraints. -/
theorem eventually_feasible_of_active {α : Type*} {l : Filter α} {w : α → Fin n → ℂ}
    (hf : Feasible z) (hw : Tendsto w l (𝓝 z))
    (hactive : ∀ i j, ‖z i - z j‖ = 2 → ∀ᶠ t in l, ‖w t i - w t j‖ ≤ 2) :
    ∀ᶠ t in l, Feasible (w t) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  rcases (hf i j).eq_or_lt with h | h
  · exact hactive i j h
  · have hi := (continuous_apply i).continuousAt.tendsto.comp hw
    have hj := (continuous_apply j).continuousAt.tendsto.comp hw
    exact ((hi.sub hj).norm.eventually (gt_mem_nhds h)).mono fun _ ha => le_of_lt ha

namespace Saturation

/-- The holomorphic product whose modulus is the objective. -/
def vand (z : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (z i - z j)

theorem norm_vand (z : Fin n → ℂ) : ‖vand z‖ = Δ z := by
  simp only [vand, Δ, norm_prod]

theorem vand_eq_zero {i j : Fin n} (hij : i ≠ j) (he : z i = z j) : vand z = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  exact sub_eq_zero.mpr he

theorem differentiable_vand {w : ℂ → Fin n → ℂ}
    (hw : ∀ i, Differentiable ℂ (fun t => w t i)) :
    Differentiable ℂ (fun t => vand (w t)) := by
  unfold vand
  exact Differentiable.fun_finsetProd fun i _ =>
    Differentiable.fun_finsetProd fun j _ => (hw i).sub (hw j)

/-- A feasible holomorphic motion through a positive local maximum cannot have
a collision, even at a parameter far outside the feasible neighborhood. -/
theorem no_collision (hpos : 0 < Δ z) (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    {w : ℂ → Fin n → ℂ} (hw : ∀ i, Differentiable ℂ (fun t => w t i))
    (h0 : w 0 = z) (hf : ∀ᶠ t in 𝓝 (0 : ℂ), Feasible (w t))
    (t : ℂ) : Function.Injective (w t) := by
  have ht : Tendsto w (𝓝 0) (𝓝 z) := by
    rw [← h0]
    exact (continuous_pi fun i => (hw i).continuous).continuousAt
  let f := fun t => vand (w t)
  have hd : Differentiable ℂ f := differentiable_vand hw
  have hm : IsLocalMax (norm ∘ f) 0 := by
    filter_upwards [hf, ht.eventually hmax] with t ht h
    change ‖vand (w t)‖ ≤ ‖vand (w 0)‖
    rw [norm_vand, norm_vand, h0]
    exact h ht
  have he : f = fun _ => f 0 :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => hd.analyticAt x) analyticOnNhd_const
      (Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hd) hm)
  intro i j hij
  by_contra hne
  have hz : vand z = 0 := by
    rw [← h0]
    exact (congrFun he t).symm.trans (vand_eq_zero hne hij)
  rw [← norm_vand, hz, norm_zero] at hpos
  exact lt_irrefl _ hpos

end Saturation

/-- Every nontrivial cut has a diameter edge at a positive local maximum. -/
theorem diameter_cut (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    (s : Set (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    ∃ i ∈ s, ∃ j ∉ s, ‖z i - z j‖ = 2 := by
  classical
  by_contra h
  let w := fun (t : ℂ) i => if i ∈ s then z i + t else z i
  have h0 : w 0 = z := by funext i; simp [w]
  have hw : ∀ i, Differentiable ℂ (fun t => w t i) := by
    intro i
    by_cases hi : i ∈ s
    · simp only [w, ite_eq_left hi]
      fun_prop
    · simp only [w, ite_eq_right hi]
      fun_prop
  have hwf : ∀ᶠ t in 𝓝 (0 : ℂ), Feasible (w t) := by
    apply eventually_feasible_of_active hf
    · rw [← h0]
      exact (continuous_pi fun i => (hw i).continuous).continuousAt
    intro i j he
    apply Eventually.of_forall
    intro t
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simpa only [w, ite_eq_left hi, ite_eq_left hj, add_sub_add_right_eq_sub] using he.le
    · exact (h ⟨i, hi, j, hj, he⟩).elim
    · exact (h ⟨j, hj, i, hi, (norm_sub_rev _ _).trans he⟩).elim
    · simpa only [w, ite_eq_right hi, ite_eq_right hj] using he.le
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := ht
  change j ∉ s at hj
  have he : w (z j - z i) i = w (z j - z i) j := by simp [w, hi, hj]
  exact hj ((Saturation.no_collision hpos hmax hw h0 hwf _ he) ▸ hi)

/-- Each vertex of a positive local maximum has a diameter partner. -/
theorem diameter_partner (hn : 2 ≤ n) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) (i : Fin n) :
    ∃ j, ‖z i - z j‖ = 2 := by
  obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; exact hn) i
  have ht : ({i} : Set (Fin n))ᶜ.Nonempty := ⟨k, hk⟩
  obtain ⟨a, ha, j, _, he⟩ := diameter_cut hf hpos hmax {i} ⟨i, rfl⟩ ht
  have h : a = i := ha
  exact ⟨j, h ▸ he⟩

end Erdos1045
