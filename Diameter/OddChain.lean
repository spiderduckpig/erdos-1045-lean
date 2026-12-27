module

public import Diameter.Defs
public import Diameter.ConeDualLegal
public import Diameter.ConeLayers
public import Diameter.PerimeterBoundary
import Diameter.BuildAfterFiltersCalc

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Dual

open Real Finset Perimeter

variable {n : ℕ} [NeZero n] {w : Dual} {z : Fin n → ℂ} {M : ℕ → ℝ}

/-- The constant shift between the angular and perimeter deficits cancels by
the sine addition formula, even when the two smaller offsets coincide. -/
private theorem split_one (ho : BoundaryOrder z) (hi : Function.Injective z)
    (hM : ∀ j, 0 < j → j < n/2 → Simple (angle n j) (M j))
    {j h : ℕ} {c : ℝ} (hh : 0 < h) (hhj : h < j) (hj : j ≤ n/2) (hc : 0 ≤ c) :
    ∑ k ∈ layers n, splitE n k (j, h, c) * angular z k ≤
      ∑ k ∈ layers n, splitT n k M (j, h, c) * V z 1 k := by
  have hl : 0 < j - h := by omega
  have he : h + (j - h) = j := by omega
  have hjk : j ∈ layers n := mem_layers.mpr ⟨by omega, hj⟩
  have hhk : h ∈ layers n := mem_layers.mpr ⟨hh, by omega⟩
  have hlk : j - h ∈ layers n := mem_layers.mpr ⟨hl, by omega⟩
  have hjp := sin_angle_pos (show 0 < j by omega) hj
  have hs := cone_split ho hi one_pos hh hl (by omega)
    (hM h hh (by omega)) (hM (j-h) hl (by omega))
  rw [he] at hs
  have ha := congrArg Real.sin (angle_add n h (j - h))
  rw [he, Real.sin_add] at ha
  simp only [splitE, splitT, mul_assoc c, ← Finset.mul_sum, sub_mul, add_mul,
    sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq',
    ite_eq_left hjk, ite_eq_left hhk, ite_eq_left hlk]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [angular_eq z hjk, angular_eq z hhk, angular_eq z hlk]
  generalize deficit z / (n : ℝ) = d
  field_simp
  linear_combination hs + d * ha

/-- Sum the geometric split estimates with the nonnegative dual multipliers. -/
theorem split_le_general (ho : BoundaryOrder z) (hi : Function.Injective z)
    (hw : w.Legal n) (hM : ∀ j, 0 < j → j < n/2 → Simple (angle n j) (M j)) :
    ∑ k ∈ layers n, (w.splits.map (splitE n k)).sum * angular z k ≤
      ∑ k ∈ layers n, (w.splits.map (splitT n k M)).sum * V z 1 k := by
  have h := hw.splits
  generalize w.splits = xs at h ⊢
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨j, b, c⟩ := a
    simp only [List.forall_mem_cons] at h
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    exact add_le_add (split_one ho hi hM h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2) (ih h.2)

/-- The split estimate for the finite dual certificate range. -/
theorem split_le (_hn : 16 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z)
    (hw : w.Legal n) (hM : ∀ j, 0 < j → j < n/2 → Simple (angle n j) (M j)) :
    ∑ k ∈ layers n, (w.splits.map (splitE n k)).sum * angular z k ≤
      ∑ k ∈ layers n, (w.splits.map (splitT n k M)).sum * V z 1 k :=
  split_le_general ho hi hw hM

end Erdos1045.Cone.Dual
