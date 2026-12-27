module

public import Diameter.SaturationHessian
public import Diameter.SaturationBridge
public import Diameter.GraphConvex
public import Diameter.GraphWeights

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Erdos1045.Saturation

variable {n : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- Heights in the two-motion argument. -/
def radii (z : Fin n → ℂ) (i : Fin n) : ℝ := ‖z i‖ ^ 2

def motionX (z Q : Fin n → ℂ) (i : Fin n) : ℂ :=
  Complex.I * (z i ^ 2 + Q i) / 2

def motionY (z Q : Fin n → ℂ) (i : Fin n) : ℂ :=
  (z i ^ 2 - Q i) / 2

theorem tree_motions {G : SimpleGraph (Fin n)} (ht : G.IsAcyclic)
    (z : Fin n → ℂ) :
    ∃ Q : Fin n → ℂ, (∀ i, (Q i).re = radii z i) ∧
      ∀ i j, G.Adj i j →
        rate z (motionX z Q) i j = 0 ∧ rate z (motionY z Q) i j = 0 := by
  let f := fun i j => (z i - z j) * conj (z i + z j)
  have ha (i j : Fin n) : (f i j).im = -(f j i).im := by
    unfold f
    rw [add_comm (z j) (z i), ← neg_sub (z j) (z i), neg_mul, Complex.neg_im]
  obtain ⟨u, hu⟩ := acyclic_primitive ht (fun i j => (f i j).im) ha
  let Q := fun i => (radii z i : ℂ) + (u i : ℂ) * Complex.I
  refine ⟨Q, fun i => by simp [Q], fun i j hij => ?_⟩
  have he : Q i - Q j = f i j := by
    apply Complex.ext
    · simp [Q, radii, f, Complex.sq_norm, Complex.normSq_apply]
      ring
    · simpa [Q] using hu i j hij
  have hx : motionX z Q i - motionX z Q j =
      Complex.I * (z i + z j).re * (z i - z j) := by
    unfold motionX
    rw [Complex.re_eq_add_conj, sub_eq_iff_eq_add.mp he]
    unfold f
    ring
  have hy : motionY z Q i - motionY z Q j =
      Complex.I * (z i + z j).im * (z i - z j) := by
    unfold motionY
    rw [Complex.im_eq_sub_conj, sub_eq_iff_eq_add.mp he]
    unfold f
    field_simp
    ring
  by_cases hn : z i - z j = 0
  · simp [rate, hn]
  · simp only [rate, hx, hy, mul_div_cancel_right₀ _ hn]
    simp

/-- The contribution of an off-diagonal pair to the sum of both Hessians. -/
theorem bend_pair (hi : Function.Injective z) (Q : Fin n → ℂ) {i j : Fin n} (hne : i ≠ j) :
    bend z (motionX z Q) i j + bend z (motionY z Q) i j =
      (Q i).re + (Q j).re - rate z (fun k => 2 * z k * Q k) i j := by
  have hn := sub_ne_zero.mpr (hi.ne hne)
  unfold bend rate motionX motionY
  rw [← Complex.add_re, ← Complex.add_re, ← Complex.sub_re]
  apply congrArg Complex.re
  let X := z i ^ 2 + Q i - (z j ^ 2 + Q j)
  have hx : (Complex.I * (z i ^ 2 + Q i) / 2 - Complex.I * (z j ^ 2 + Q j) / 2) =
      Complex.I * X / 2 := by unfold X; ring
  rw [hx, div_pow, div_pow, mul_pow, Complex.I_sq]
  unfold X
  field_simp
  ring

/-- Use zero diagonal in a signed complete graph. -/
def signed (μ : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  μ i j - (if i = j then 0 else 1)

theorem signed_symm (h : Equilibrium z μ) (i j : Fin n) :
    signed μ i j = signed μ j i := by
  unfold signed
  simp only [h.symm i j, eq_comm (a := i)]

theorem signed_row (μ : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j, signed μ i j = (∑ j, μ i j) - ((n : ℝ) - 1) := by
  have hi : 1 ≤ n := (Nat.zero_le i.val).trans_lt i.isLt
  have hh : (∑ j, if i = j then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
    rw [← sum_erase univ (a := i) (by simp)]
    rw [sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun j hj => ite_eq_right (mem_erase.mp hj).1.symm)]
    simp [Nat.cast_sub hi]
  simp only [signed, sum_sub_distrib, hh]

def defect (z : Fin n → ℂ) (μ : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ((∑ j, μ i j) - ((n : ℝ) - 1)) * radii z i

theorem trace_identity (hi : Function.Injective z) (h : Equilibrium z μ)
    (Q : Fin n → ℂ) (hQ : ∀ i, (Q i).re = radii z i) :
    curvature z μ (motionX z Q) + curvature z μ (motionY z Q) =
      2 * defect z μ := by
  let v := fun k => 2 * z k * Q k
  have hp (i j : Fin n) :
      (μ i j - 1) * bend z (motionX z Q) i j + (μ i j - 1) * bend z (motionY z Q) i j =
        signed μ i j * radii z i + signed μ j i * radii z j -
          (μ i j - 1) * rate z v i j := by
    by_cases he : i = j
    · subst j; simp [bend, signed, h.diag]
    rw [← mul_add, bend_pair hi Q he, hQ, hQ, signed_symm h j i]
    simp only [signed, ite_eq_right he, v]
    ring
  have hz : (∑ i, ∑ j, (μ i j - 1) * rate z v i j) = 0 := by
    simp only [sub_mul, one_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (h.rate_eq v).symm
  have hh : (∑ i, ∑ j, signed μ i j * radii z i) = defect z μ := by
    simp only [← sum_mul, signed_row μ, defect]
  unfold curvature
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, hp, sum_sub_distrib, sum_add_distrib]
  rw [hz, sub_zero, sum_comm (f := fun i j => signed μ j i * radii z j), hh, two_mul]

/-- On a tree both motions are tangent to all contacts. -/
theorem defect_tree (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) (h : Equilibrium z μ)
    (ht : (diameterGraph z).IsAcyclic) : defect z μ ≤ 0 := by
  obtain ⟨Q, hQ, hm⟩ := tree_motions ht z
  have hv (v : Fin n → ℂ) (hv : ∀ i j, (diameterGraph z).Adj i j → rate z v i j = 0) :
      curvature z μ v ≤ 0 := by
    refine curvature_nonpos hf hpos hmax h (ratesOnto_forest ht) v
      (fun i j he => (hv i j he).le) ?_
    exact fun i j hn => hv i j (of_not_not fun hh => hn (h.support i j hh))
  have ex := hv (motionX z Q) (fun i j he => (hm i j he).1)
  have ey := hv (motionY z Q) (fun i j he => (hm i j he).2)
  linarith [trace_identity (Δ_pos_iff.mp hpos) h Q hQ]

/-- A zero multiplier can be omitted from both tree motions. -/
theorem defect_zero_edge (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) (h : Equilibrium z μ)
    {a b : Fin n} (hab : (diameterGraph z).Adj a b) (hz : μ a b = 0)
    (ht : ((diameterGraph z).deleteEdges {s(a,b)}).IsAcyclic) : defect z μ ≤ 0 := by
  obtain ⟨Q, hQ, hm⟩ := tree_motions ht z
  have hr := ratesOnto_delete hf (Δ_pos_iff.mp hpos) hab ht
  have ex := curvature_nonpos_except hf hpos hmax h hr (motionX z Q) hz
    (fun i j he hn => (hm i j (SimpleGraph.deleteEdges_adj.mpr ⟨he, hn⟩)).1)
  have ey := curvature_nonpos_except hf hpos hmax h hr (motionY z Q) hz
    (fun i j he hn => (hm i j (SimpleGraph.deleteEdges_adj.mpr ⟨he, hn⟩)).2)
  linarith [trace_identity (Δ_pos_iff.mp hpos) h Q hQ]

theorem defect_of_failure (hn : 3 ≤ n) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) (h : Equilibrium z μ)
    (ho : BoundaryOrder z)
    (hfail : ¬ ((diameterEdges z).card = n ∧
      ∀ i j, (diameterGraph z).Adj i j → 0 < μ i j)) : defect z μ ≤ 0 := by
  have ht := diameterGraph_thrackle hf (Δ_pos_iff.mp hpos) ho
  have hc := diameterGraph_connected (by omega : 0 < n) (diameter_cut hf hpos hmax)
  by_cases he : (diameterEdges z).card = n
  · have hh : ¬ ∀ i j, (diameterGraph z).Adj i j → 0 < μ i j := fun p => hfail ⟨he, p⟩
    push Not at hh
    obtain ⟨a, b, hab, hz⟩ := hh
    have hb : ¬ (diameterGraph z).IsBridge s(a,b) :=
      fun e => hz.not_gt (h.bridge_pos hf hpos hmax hab e)
    exact defect_zero_edge hf hpos hmax h hab (le_antisymm hz (h.nonneg a b))
      (ht.tree_delete_of_not_bridge hc hab hb).isAcyclic
  exact defect_tree hf hpos hmax h (ht.tree_of_not_full hc he).isAcyclic

end Erdos1045.Saturation
