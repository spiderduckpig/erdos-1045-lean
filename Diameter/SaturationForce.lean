module

public import Diameter.SaturationLift

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045.Saturation

variable {n m l : ℕ} [NeZero n] [NeZero m]
  {z : Fin n → ℂ} {μ F : Fin n → Fin n → ℝ} {G : SimpleGraph (Fin n)}

omit [NeZero n] in
theorem load_neg (K : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    voltageLoad K (-y) i = -voltageLoad K y i := by
  simp only [voltageLoad, Pi.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem greenPair_transfer (hF : BoundaryGreen z F) (T : Fin n → Fin l)
    (X H : Fin l → ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, voltageLoad (inverseSquare z) y i = H (T (i+1)) - H (T i)) :
    greenPair F T X H = -(∑ i, X (T i) * (y i - y (i-1))) := by
  rw [greenPair, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := hF.transfer (t := fun j => H (T j)) hy i
  calc
    _ = X (T i) * (∑ j, green F i j * H (T j)) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [he]; ring

/-- The integrated force polygon with edge weights from the logarithmic multipliers. -/
def ForcePolygon (o : ContactOrder G m) (z : Fin n → ℂ) (μ : Fin n → Fin n → ℝ)
    (q : Fin (2*m) → ℂ) : Prop :=
  ∀ r, q (r+1) - q r = sideWeight o μ r • (z (o.source r) - z (o.target r))

variable {q : Fin (2*m) → ℂ} {H : Fin (2*m) → ℝ}

theorem lift_of_plane {o : ContactOrder G m} (hq : ForcePolygon o z μ q)
    (hH : Plane q H) :
    ∃ y, Plane z y ∧ Lifted o μ y H := by
  obtain ⟨a,b,c,he⟩ := hH
  let y := fun i => a + b * (z i).re + c * (z i).im
  refine ⟨y, ⟨a,b,c,fun _ => rfl⟩, fun r => ?_⟩
  have hx := congrArg Complex.re (hq r)
  have hy := congrArg Complex.im (hq r)
  simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hx hy
  rw [he, he]
  unfold y
  rw [sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy]
  ring

variable (h : Equilibrium z μ) (o : ContactOrder h.positiveGraph m)

theorem forcePair_kill (hF : BoundaryGreen z F) (hq : ForcePolygon o z μ q)
    (H : Fin (2*m) → ℝ) (hH : Plane q H) (X : Fin (2*m) → ℝ) :
    forcePair o F (sideWeight o μ) H X = 0 := by
  obtain ⟨y,hy,hL⟩ := lift_of_plane hq hH
  have hs (i : Fin n) :
      voltageLoad (inverseSquare z) y i = H (o.siteStart (i+1)) - H (o.siteStart i) :=
    (load_plane h hy i).trans (lift_source h o hL i).symm
  have ht (i : Fin n) : voltageLoad (inverseSquare z) (-y) i =
      H (targetStart o (i+1)) - H (targetStart o i) := by
    rw [load_neg, load_plane h hy, lift_target h o hL]
  rw [forcePair_symm o hF, forcePair, lift_parts h o hL,
    greenPair_transfer hF _ _ _ _ hs, greenPair_transfer hF _ _ _ _ ht]
  have hh (i : Fin n) : (-y) i - (-y) (i-1) = -(y i - y (i-1)) := by
    simp only [Pi.neg_apply]; ring
  simp only [hh, mul_neg, sum_neg_distrib]
  ring

theorem force_stress (hF : BoundaryGreen z F) (hq : ForcePolygon o z μ q)
    (hns : ∀ i, ∃ a b, h.positiveGraph.Adj a b ∧ a ≠ i ∧ b ≠ i) :
    PolygonStress q (forcePair o F (sideWeight o μ)) where
  symm := forcePair_symm o hF _
  add := forcePair_add o F _
  scale := forcePair_smul o F _
  kill := forcePair_kill h o hF hq
  across := forcePair_across o hF hns _

theorem force_polygon (ho : BoundaryOrder z) :
    ∃ q : Fin (2*m) → ℂ, BoundaryOrder q ∧ ForcePolygon o z μ q :=
  o.force_polygon ho (sideWeight o μ) (sideWeight_pos h o) (sideWeight_periodic h o)

/-- If a lifted height is affine on the force polygon and the site load balances,
the original height is affine on the sites. -/
theorem plane_of_lift {y : Fin n → ℝ} (hi : Function.Injective z)
    (hq : ForcePolygon o z μ q) (hl : Lifted o μ y H)
    (he : ∀ i, voltageLoad (inverseSquare z) y i = voltageLoad (force μ) y i)
    (hp : Plane q H) : Plane z y := by
  obtain ⟨x,hx,hL⟩ := lift_of_plane hq hp
  have hh (i : Fin n) : voltageLoad (inverseSquare z) (y-x) i = 0 := by
    rw [voltageLoad_sub, he, load_plane h hx, ← lift_source h o hl, ← lift_source h o hL,
      sub_self]
  obtain ⟨d,hd⟩ := constant_of_load_zero hi hh
  obtain ⟨a,b,c,hx⟩ := hx
  refine ⟨d+a,b,c,fun i => ?_⟩
  have ht : y i - x i = d := hd i
  rw [sub_eq_iff_eq_add.mp ht, hx]
  ring

end Erdos1045.Saturation
