module

public import Diameter.SaturationArc
public import Diameter.SaturationSites
public import Diameter.GraphPositive
public import Diameter.ConvexForce

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045.Saturation

variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
  {G : SimpleGraph (Fin n)} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- Discrete summation by parts on a cyclic list. -/
theorem cyclic_parts (u y : Fin n → ℝ) :
    (∑ i, (u (i+1) - u i) * y i) = -(∑ i, u i * (y i - y (i-1))) := by
  have h : (∑ i, u (i+1) * y i) = ∑ i, u i * y (i-1) := by
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => u i * y (i-1))
  simp only [sub_mul, mul_sub, sum_sub_distrib, h]
  ring

theorem label_parts (s : Fin l → Fin n) (t : Fin n → Fin l) (X : Fin l → ℝ)
    (hs : ∀ i, (∑ r, if s r = i then X (r+1) - X r else 0) = X (t (i+1)) - X (t i))
    (y : Fin n → ℝ) :
    (∑ r, (X (r+1) - X r) * y (s r)) = -(∑ i, X (t i) * (y i - y (i-1))) := by
  rw [← cyclic_parts (fun i => X (t i)) y]
  simp_rw [← hs, sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  exact sum_congr rfl fun r _ => by simp

/-- Side weights on the force polygon, with both orientations. -/
def sideWeight (o : ContactOrder G m) (μ : Fin n → Fin n → ℝ) (r : Fin (2*m)) : ℝ :=
  force μ (o.source r) (o.target r)

/-- A lift integrates the force differences of a site height. -/
def Lifted (o : ContactOrder G m) (μ : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (H : Fin (2*m) → ℝ) : Prop :=
  ∀ r, H (r+1) - H r = sideWeight o μ r * (y (o.source r) - y (o.target r))

variable (h : Equilibrium z μ) (o : ContactOrder h.positiveGraph m)

theorem sideWeight_pos (r : Fin (2*m)) : 0 < sideWeight o μ r :=
  div_pos (o.adj r : 0 < μ (o.source r) (o.target r)) (by norm_num)

theorem sideWeight_periodic (r : Fin (2*m)) : sideWeight o μ (r+Word.half m) = sideWeight o μ r := by
  rw [sideWeight, sideWeight, o.source_half, o.target_half, force_symm h]

theorem exists_lift (y : Fin n → ℝ) : ∃ H, Lifted o μ y H := by
  apply cyclic_primitive
  have he := o.sum_eq (fun i j => force μ i j * (y i - y j)) (by
    intro i j he
    simp [force, h.positiveGraph_zero _ _ he])
  exact he.trans (voltageLoad_sum (force_symm h) y)

variable {y : Fin n → ℝ} {H : Fin (2*m) → ℝ}

theorem lift_source (hH : Lifted o μ y H) (i : Fin n) :
    H (o.siteStart (i+1)) - H (o.siteStart i) = voltageLoad (force μ) y i := by
  rw [← o.source_sum]
  unfold Lifted at hH
  simp_rw [hH]
  exact o.sum_source_eq (fun a b => force μ a b * (y a - y b))
    (fun a b he => by simp [force, h.positiveGraph_zero _ _ he]) i

theorem lift_target (hH : Lifted o μ y H) (i : Fin n) :
    H (targetStart o (i+1)) - H (targetStart o i) = -voltageLoad (force μ) y i := by
  rw [targetStart, targetStart, ← o.target_sum]
  unfold Lifted at hH
  simp_rw [hH]
  rw [show (∑ r, if o.target r = i then sideWeight o μ r * (y (o.source r) - y (o.target r))
      else 0) = ∑ j, force μ j i * (y j - y i) from
      o.sum_target_eq (fun a b => force μ a b * (y a - y b))
        (fun a b he => by simp [force, h.positiveGraph_zero _ _ he]) i]
  rw [voltageLoad, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [force_symm h j i]; ring

theorem lift_edge_energy (hH : Lifted o μ y H) :
    edgePair (sideWeight o μ) H H = 2 * ∑ i, y i * voltageLoad (force μ) y i := by
  rw [← voltageLoad_energy (force_symm h)]
  have he := o.sum_eq (fun i j => force μ i j * (y i - y j) ^ 2)
    (fun i j hn => by simp [force, h.positiveGraph_zero _ _ hn])
  refine Eq.trans ?_ he
  refine sum_congr rfl fun r _ => ?_
  rw [hH, inv_mul_cancel_left₀ (sideWeight_pos h o r).ne']
  unfold sideWeight
  ring

theorem lift_parts (hH : Lifted o μ y H) (X : Fin (2*m) → ℝ) :
    edgePair (sideWeight o μ) X H =
      (∑ i, X (targetStart o i) * (y i - y (i-1))) -
      ∑ i, X (o.siteStart i) * (y i - y (i-1)) := by
  have hs := label_parts o.source o.siteStart X (o.source_sum X) y
  have ht := label_parts o.target (targetStart o) X (o.target_sum X) y
  rw [← neg_sub_neg (∑ i, X (o.siteStart i) * (y i - y (i-1)))
    (∑ i, X (targetStart o i) * (y i - y (i-1))), ← hs, ← ht, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [hH]
  have hn := (sideWeight_pos h o r).ne'
  field_simp

end Erdos1045.Saturation
