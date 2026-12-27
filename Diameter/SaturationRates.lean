module

public import Diameter.SaturationEquilibrium
public import Diameter.GraphTree
public import Diameter.Convex
import Diameter.BuildAfterSaturationSecond

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045.Saturation

variable {n : ℕ} {z : Fin n → ℂ}

/-- Independent prescriptions of logarithmic velocities on all contacts. -/
def RatesOnto (z : Fin n → ℂ) : Prop :=
  ∀ r : Fin n → Fin n → ℝ, (∀ i j, r i j = r j i) →
    ∃ v, ∀ i j, ‖z i - z j‖ = 2 → rate z v i j = r i j

theorem ratesOnto_forest (ht : (diameterGraph z).IsAcyclic) : RatesOnto z := by
  intro r hr
  let f := fun i j => (r i j : ℂ) * (z i - z j)
  have hf (i j : Fin n) : f i j = -f j i := by
    unfold f
    rw [hr i j, ← neg_sub (z j) (z i), mul_neg]
  obtain ⟨v, hv⟩ := acyclic_primitive ht f hf
  refine ⟨v, fun i j hij => ?_⟩
  have hn : z i - z j ≠ 0 := norm_ne_zero_iff.mp (hij.symm ▸ two_ne_zero)
  rw [rate, hv i j hij]
  simp [f, hn]

/-- Distinct unordered diameter pairs have nonparallel directions. -/
theorem diameter_ratio_im_ne (hf : Feasible z) (hi : Function.Injective z)
    {a b i j : Fin n} (hab : ‖z a - z b‖ = 2) (hij : ‖z i - z j‖ = 2)
    (hne : s(i,j) ≠ s(a,b)) :
    ((z a - z b) / (z i - z j)).im ≠ 0 := by
  intro he
  have hn : z i - z j ≠ 0 := norm_ne_zero_iff.mp (hij.symm ▸ two_ne_zero)
  let q := (z a - z b) / (z i - z j)
  have hq : ‖q‖ = 1 := by simp [q, hab, hij]
  have hsq : q.re ^ 2 = 1 := by
    have hh := Complex.sq_norm_sub_sq_re q
    change q.im = 0 at he
    rw [hq, he] at hh
    linarith
  apply hne
  rcases sq_eq_one_iff.mp hsq with hp | hp
  · have hone : q = 1 := Complex.ext hp (by simpa using he)
    have hz := (div_eq_iff hn).mp hone
    rw [one_mul] at hz
    obtain ⟨h₁,h₂⟩ := diameter_arg_unique hf hi hab hij (congrArg Complex.arg hz)
    rw [h₁,h₂]
  · have hone : q = -1 := Complex.ext (by simpa using hp) (by simpa using he)
    have hz := (div_eq_iff hn).mp hone
    rw [neg_one_mul, neg_sub] at hz
    obtain ⟨h₁,h₂⟩ := diameter_arg_unique hf hi hab ((norm_sub_rev _ _).trans hij)
      (congrArg Complex.arg hz)
    rw [h₁,h₂,Sym2.eq_swap]

/-- Prescribe the real coordinate in the direction of a deleted edge.
The second coordinate can then be recovered by integration on the forest. -/
theorem ratesOnto_delete (hf : Feasible z) (hi : Function.Injective z)
    {a b : Fin n} (hab : (diameterGraph z).Adj a b)
    (ht : ((diameterGraph z).deleteEdges {s(a,b)}).IsAcyclic) : RatesOnto z := by
  intro r hr
  let D := z a - z b
  let x := fun i => if i = a then r a b else 0
  let q := fun i j => D / (z i - z j)
  let f := fun i j => ((x i - x j) * (q i j).re - r i j) / (q i j).im
  have hq (i j : Fin n) : q j i = -q i j := by
    unfold q
    rw [← neg_sub (z i) (z j), div_neg]
  have hantisym (i j : Fin n) : f i j = -f j i := by
    unfold f
    rw [hq i j, hr j i, Complex.neg_re, Complex.neg_im, div_neg, neg_neg]
    ring
  obtain ⟨y, hy⟩ := acyclic_primitive ht f hantisym
  let v := fun i => ((x i : ℂ) + (y i : ℂ) * Complex.I) * D
  have he (i j : Fin n) :
      rate z v i j = (x i - x j) * (q i j).re - (y i - y j) * (q i j).im := by
    unfold rate v q
    rw [← sub_mul, mul_div_assoc, Complex.mul_re]
    simp
  have hra : rate z v a b = r a b := by
    have hd : D ≠ 0 := sub_ne_zero.mpr (hi.ne hab.ne)
    have hone : q a b = 1 := div_self hd
    rw [he, hone]
    simp [x, hab.ne.symm]
  refine ⟨v, fun i j hij => ?_⟩
  by_cases hne : s(i,j) = s(a,b)
  · rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hra
    · rw [rate_comm, hr i j]
      exact hra
  have hn : (q i j).im ≠ 0 := diameter_ratio_im_ne hf hi hab hij hne
  rw [he, hy i j (SimpleGraph.deleteEdges_adj.mpr ⟨hij, hne⟩)]
  unfold f
  rw [div_mul_cancel₀ _ hn]
  ring

theorem ratesOnto (hf : Feasible z) (hi : Function.Injective z)
    (ht : Thrackle (diameterGraph z)) (hc : (diameterGraph z).Connected) :
    RatesOnto z := by
  by_cases h : (diameterGraph z).IsAcyclic
  · exact ratesOnto_forest h
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge] at h
  push Not at h
  obtain ⟨a, b, hab, hb⟩ := h
  exact ratesOnto_delete hf hi hab (ht.tree_delete_of_not_bridge hc hab hb).isAcyclic

end Erdos1045.Saturation
