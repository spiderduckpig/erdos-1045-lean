module

public import Diameter.SaturationForce

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045

variable {n m : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

namespace Saturation

/-- The two Green comparisons use opposite signs of the same test voltage.
Their linear terms add to twice the full cycle energy. -/
theorem transfer_stress [NeZero n] [NeZero m] (h : Equilibrium z μ)
    (o : ContactOrder h.positiveGraph m) {F : Fin n → Fin n → ℝ} (hF : BoundaryGreen z F)
    {q : Fin (2*m) → ℂ} (hq : ForcePolygon o z μ q) (ho : BoundaryOrder q) (hm : 2 ≤ m)
    (hns : ∀ i, ∃ a b, h.positiveGraph.Adj a b ∧ a ≠ i ∧ b ≠ i)
    (hi : Function.Injective z) (y : Fin n → ℝ)
    (hle : (∑ i, y i * voltageLoad (inverseSquare z) y i) ≤
      ∑ i, y i * voltageLoad (force μ) y i) :
    Plane z y := by
  obtain ⟨H,hH⟩ := exists_lift h o y
  have hP := force_stress h o hF hq hns
  have hE := lift_edge_energy h o hH
  have hparts := lift_parts h o hH H
  have hs := hF.bound (fun i => H (o.siteStart i)) (-y)
  have ht := hF.bound (fun i => H (targetStart o i)) y
  have hn (i : Fin n) : (-y) i - (-y) (i-1) = -(y i - y (i-1)) := by
    simp only [Pi.neg_apply]; ring
  have he (i : Fin n) : (-y) i * voltageLoad (inverseSquare z) (-y) i =
      y i * voltageLoad (inverseSquare z) y i := by
    rw [load_neg, Pi.neg_apply, neg_mul_neg]
  simp only [hn, he, mul_neg, sum_neg_distrib] at hs
  have hB : forcePair o F (sideWeight o μ) H H ≤ 0 := by
    unfold forcePair greenPair
    linarith only [hs,ht,hE,hparts,hle]
  have hnon := hP.nonneg ho (by omega) H
  have hrev : (∑ i, ∑ j, green F i j * H (targetStart o i) * H (targetStart o j)) ≤
      2 * (∑ i, H (targetStart o i) * (y i - y (i-1))) -
        ∑ i, y i * voltageLoad (inverseSquare z) y i := by
    unfold forcePair greenPair at hnon
    linarith only [hs,hnon,hE,hparts,hle]
  have hload := hF.load_of_bound_eq (H := fun i => H (targetStart o i)) (y := y) hrev
  have hbal (i : Fin n) :
      voltageLoad (inverseSquare z) y i = voltageLoad (force μ) y i := by
    rw [hload, ← neg_sub, lift_target h o hH, neg_neg]
  exact plane_of_lift h o hi hq hH hbal (hP.affine ho (by omega) H hB)

end Saturation

open Saturation

/-- At an equilibrium in boundary order, the contact energy cannot reach
the complete inverse-square energy except on affine heights. -/
theorem Equilibrium.plane_of_energy_le (h : Equilibrium z μ) (hn : 3 ≤ n)
    (hf : Feasible z) (hi : Function.Injective z) (ho : BoundaryOrder z)
    (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2) (y : Fin n → ℝ)
    (hle : (∑ i, y i * voltageLoad (inverseSquare z) y i) ≤
      ∑ i, y i * voltageLoad (force μ) y i) :
    Plane z y := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m,hm,hm₂,_,⟨o⟩⟩ := h.positive_order hf hi ho hp hn
  obtain ⟨F,hF⟩ := ho.exists_green hf hi hp (by omega)
  obtain ⟨q,hqo,hq⟩ := force_polygon h o ho
  exact transfer_stress h o hF hq hqo hm₂ (h.nonstar hi ho hn) hi y hle

/-- The positive semidefinite stress inequality, with an exact kernel.
Both sums are on directed pairs. The force weights are the logarithmic
multipliers divided by the squared diameter. -/
theorem Equilibrium.stress_ordered (h : Equilibrium z μ) (hn : 3 ≤ n)
    (hf : Feasible z) (hi : Function.Injective z) (ho : BoundaryOrder z)
    (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2) (y : Fin n → ℝ) :
    (∑ i, ∑ j, force μ i j * (y i - y j) ^ 2) ≤
        (∑ i, ∑ j, inverseSquare z i j * (y i - y j) ^ 2) ∧
    ((∑ i, ∑ j, force μ i j * (y i - y j) ^ 2) =
        (∑ i, ∑ j, inverseSquare z i j * (y i - y j) ^ 2) ↔ Plane z y) := by
  rw [voltageLoad_energy (force_symm h), voltageLoad_energy (inverseSquare_symm z)]
  have he (hy : Plane z y) :
      (∑ i, y i * voltageLoad (force μ) y i) =
      ∑ i, y i * voltageLoad (inverseSquare z) y i := by
    simp only [load_plane h hy]
  constructor
  · by_contra! hh
    have hp' := h.plane_of_energy_le hn hf hi ho hp y (by linarith)
    linarith [he hp']
  · exact ⟨fun hh => h.plane_of_energy_le hn hf hi ho hp y (by linarith),
      fun hy => by rw [he hy]⟩

end Erdos1045
