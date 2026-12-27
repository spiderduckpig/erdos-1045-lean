module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Erdos1045

open scoped Real ComplexConjugate

variable {n : ℕ} {z : Fin n → ℂ}

/-- Real scalar product on the complex plane. -/
def planeDot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- Determinant of a pair of vectors in the oriented complex plane. -/
def planeDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Twice the signed area of a triangle. -/
def orient (a b c : ℂ) : ℝ := planeDet (b - a) (c - a)

/-- Every increasing triple is strictly counterclockwise. -/
def BoundaryOrder (z : Fin n → ℂ) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < orient (z i) (z j) (z k)

theorem planeDot_eq_re (u v : ℂ) : planeDot u v = (conj u * v).re := by
  simp [planeDot]

theorem planeDet_eq_im (u v : ℂ) : planeDet u v = (conj u * v).im := by
  simp [planeDet, sub_eq_add_neg]

theorem orient_eq_im (a b c : ℂ) : orient a b c = (conj (b - a) * (c - a)).im :=
  planeDet_eq_im _ _

theorem orient_swap (a b c : ℂ) : orient a b c = -orient a c b := by
  unfold orient planeDet
  ring

theorem orient_cycle (a b c : ℂ) : orient a b c = orient b c a := by
  simp only [orient, planeDet, Complex.sub_re, Complex.sub_im]
  ring

theorem planeDot_swap_sub (u a b : ℂ) : planeDot u (a - b) = -planeDot u (b - a) := by
  simp only [planeDot, Complex.sub_re, Complex.sub_im]
  ring

theorem planeDot_sub_eq (a b c : ℂ) :
    2 * planeDot (a - b) (a - c) = ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 - ‖c - b‖ ^ 2 := by
  simp only [planeDot, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- A diameter exposes its first endpoint with a quadratic margin. -/
theorem diameter_exposes_sq (hf : Feasible z) {i j : Fin n}
    (hij : ‖z i - z j‖ = 2) (k : Fin n) :
    ‖z i - z k‖ ^ 2 ≤ 2 * planeDot (z i - z j) (z i - z k) := by
  rw [planeDot_sub_eq, hij]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (hf k j) 2]

theorem diameter_exposes (hf : Feasible z) (hi : Function.Injective z)
    {i j : Fin n} (hij : ‖z i - z j‖ = 2) {k : Fin n} (hik : i ≠ k) :
    0 < planeDot (z i - z j) (z i - z k) := by
  have h : 0 < ‖z i - z k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hik))
  linarith only [diameter_exposes_sq hf hij k, pow_pos h 2]

/-- A diameter and a normal exposing a third point have opposite orientation
to the triangle in which the diameter is traversed from its exposed tip. -/
theorem diameter_orient_neg (hf : Feasible z) (hi : Function.Injective z)
    {i j k : Fin n} (hij : ‖z i - z j‖ = 2) (hik : i ≠ k) (hjk : j ≠ k)
    {v : ℂ} (hki : 0 < planeDot v (z k - z i)) (hkj : 0 < planeDot v (z k - z j)) :
    planeDet (z i - z j) v * orient (z i) (z j) (z k) < 0 := by
  have hji : ‖z j - z i‖ = 2 := (norm_sub_rev _ _).trans hij
  have h₁ := mul_pos (diameter_exposes hf hi hij hik) hkj
  have h₂ := mul_pos (diameter_exposes hf hi hji hjk) hki
  have hsum := add_pos h₁ h₂
  simp only [planeDot, planeDet, orient, Complex.sub_re, Complex.sub_im] at hsum ⊢
  linarith only [hsum]

/-- Two disjoint diameter segments strictly straddle each other's lines. -/
theorem diameter_cross (hf : Feasible z) (hi : Function.Injective z)
    {i j k l : Fin n} (hij : ‖z i - z j‖ = 2) (hkl : ‖z k - z l‖ = 2)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    orient (z i) (z j) (z k) * orient (z i) (z j) (z l) < 0 := by
  have hlk : ‖z l - z k‖ = 2 := (norm_sub_rev _ _).trans hkl
  have hk := diameter_orient_neg hf hi hij hik hjk
    (diameter_exposes hf hi hkl hik.symm) (diameter_exposes hf hi hkl hjk.symm)
  have hl := diameter_orient_neg hf hi hij hil hjl
    (diameter_exposes hf hi hlk hil.symm) (diameter_exposes hf hi hlk hjl.symm)
  have he : planeDet (z i - z j) (z l - z k) = -planeDet (z i - z j) (z k - z l) := by
    simp only [planeDet, Complex.sub_re, Complex.sub_im]
    ring
  rw [he, neg_mul, neg_lt_zero] at hl
  rcases mul_neg_iff.mp hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact mul_neg_of_neg_of_pos hb (pos_of_mul_pos_right hl ha.le)
  · exact mul_neg_of_pos_of_neg hb (neg_of_mul_pos_right hl ha.le)

/-- A vector for which the orthogonal projection of site `i` is a strict maximum. -/
def Exposes (z : Fin n → ℂ) (i : Fin n) (u : ℂ) : Prop :=
  ∀ ⦃k : Fin n⦄, i ≠ k → 0 < planeDot u (z i - z k)

theorem Exposes.unique {i j : Fin n} {u : ℂ} (hx : Exposes z i u) (hy : Exposes z j u) :
    i = j := by
  by_contra h
  have hi := hx h
  rw [planeDot_swap_sub] at hi
  exact (not_lt_of_ge (neg_nonpos.mpr (hy (Ne.symm h)).le)) hi

theorem diameter_arg_unique (hf : Feasible z) (hi : Function.Injective z)
    {i j k l : Fin n} (hij : ‖z i - z j‖ = 2) (hkl : ‖z k - z l‖ = 2)
    (he : (z i - z j).arg = (z k - z l).arg) : i = k ∧ j = l := by
  have heq := Complex.ext_norm_arg (hij.trans hkl.symm) he
  have hx : Exposes z i (z i - z j) := fun _ h => diameter_exposes hf hi hij h
  have hy : Exposes z k (z k - z l) := fun _ h => diameter_exposes hf hi hkl h
  rw [heq] at hx
  have hik := hx.unique hy
  subst k
  exact ⟨rfl, hi (sub_right_inj.mp heq)⟩

theorem planeDet_arg (u v : ℂ) :
    planeDet u v = ‖u‖ * ‖v‖ * Real.sin (v.arg - u.arg) := by
  rw [Real.sin_sub]
  calc
    planeDet u v =
        (‖u‖ * Real.cos u.arg) * (‖v‖ * Real.sin v.arg) -
        (‖u‖ * Real.sin u.arg) * (‖v‖ * Real.cos v.arg) := by
      simp only [planeDet, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    _ = _ := by ring

private theorem orient_of_two_dets {x y z u v w : ℂ}
    (hxy : 0 < planeDot u (x - y)) (hxz : 0 < planeDot u (x - z))
    (hyx : 0 < planeDot v (y - x)) (hyz : 0 < planeDot v (y - z))
    (hzx : 0 < planeDot w (z - x)) (hzy : 0 < planeDot w (z - y))
    (huv : 0 < planeDet u v) (hvw : 0 < planeDet v w) :
    0 < orient x y z := by
  rcases le_total 0 (planeDot v (x - z)) with h | h
  · apply pos_of_mul_pos_right _ huv.le
    have hs := add_pos_of_pos_of_nonneg (mul_pos hxz hyx) (mul_nonneg hxy.le h)
    simp only [planeDot, planeDet, orient, Complex.sub_re, Complex.sub_im] at hs ⊢
    linarith only [hs]
  · apply pos_of_mul_pos_right _ hvw.le
    rw [planeDot_swap_sub, neg_nonpos] at h
    have hs := add_pos_of_pos_of_nonneg (mul_pos hyz hzx) (mul_nonneg h hzy.le)
    simp only [planeDot, planeDet, orient, Complex.sub_re, Complex.sub_im] at hs ⊢
    linarith only [hs]

/-- Sorting any choice of strictly exposing normals sorts the corresponding sites.
Among the three circular gaps, at least two are strictly smaller than `π`. -/
theorem Exposes.orient_pos {i j k : Fin n} {u v w : ℂ}
    (hx : Exposes z i u) (hy : Exposes z j v) (hz : Exposes z k w)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hw : 0 < ‖w‖)
    (huv : u.arg < v.arg) (hvw : v.arg < w.arg) :
    0 < orient (z i) (z j) (z k) := by
  have h₁ (h : v.arg - u.arg < π) : 0 < planeDet u v := by
    rw [planeDet_arg]
    exact mul_pos (mul_pos hu hv) (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr huv) h)
  have h₂ (h : w.arg - v.arg < π) : 0 < planeDet v w := by
    rw [planeDet_arg]
    exact mul_pos (mul_pos hv hw) (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hvw) h)
  have h₃ (h : π < w.arg - u.arg) : 0 < planeDet w u := by
    rw [planeDet_arg, ← Real.sin_add_two_pi]
    exact mul_pos (mul_pos hw hu) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith only [Complex.arg_lt_arg_add_two_pi w u]) (by linarith only [h]))
  by_cases ha : v.arg - u.arg < π
  · by_cases hb : w.arg - v.arg < π
    · exact orient_of_two_dets (hx hij) (hx hik) (hy hij.symm) (hy hjk) (hz hik.symm)
        (hz hjk.symm) (h₁ ha) (h₂ hb)
    · rw [orient_cycle, orient_cycle]
      exact orient_of_two_dets (hz hik.symm) (hz hjk.symm) (hx hik) (hx hij) (hy hjk)
        (hy hij.symm) (h₃ (by linarith only [huv, hb])) (h₁ ha)
  · rw [orient_cycle]
    exact orient_of_two_dets (hy hjk) (hy hij.symm) (hz hjk.symm) (hz hik.symm)
      (hx hij) (hx hik) (h₂ (by linarith only [ha, Complex.arg_lt_arg_add_two_pi w u]))
      (h₃ (by linarith only [ha, hvw]))

/-- The angle of the outward diameter determines the positive boundary order.
The chosen diameter partner at a site need not be unique. -/
theorem boundaryOrder_sort (hf : Feasible z) (hi : Function.Injective z)
    (p : Fin n → Fin n) (hp : ∀ i, ‖z i - z (p i)‖ = 2) :
    BoundaryOrder (z ∘ Tuple.sort (fun i => (z i - z (p i)).arg)) := by
  let u (i : Fin n) := z i - z (p i)
  let f (i : Fin n) := (u i).arg
  let σ := Tuple.sort f
  have hex (i : Fin n) : Exposes z i (u i) :=
    fun _ h => diameter_exposes hf hi (hp i) h
  have hu (i : Fin n) : 0 < ‖u i‖ := by
    change 0 < ‖z i - z (p i)‖
    rw [hp]
    norm_num
  have hlt {i j : Fin n} (h : i < j) : (u (σ i)).arg < (u (σ j)).arg := by
    refine lt_of_le_of_ne (Tuple.monotone_sort f h.le) ?_
    intro he
    exact (σ.injective.ne h.ne) (diameter_arg_unique hf hi (hp (σ i)) (hp (σ j)) he).1
  intro i j k hij hjk
  exact (hex (σ i)).orient_pos (hex (σ j)) (hex (σ k)) (σ.injective.ne hij.ne)
    (σ.injective.ne hjk.ne) (σ.injective.ne (hij.trans hjk).ne) (hu _) (hu _) (hu _)
    (hlt hij) (hlt hjk)

theorem exists_boundaryOrder (hf : Feasible z) (hi : Function.Injective z)
    (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2) :
    ∃ σ : Equiv.Perm (Fin n), BoundaryOrder (z ∘ σ) := by
  choose p h using hp
  exact ⟨_, boundaryOrder_sort hf hi p h⟩

theorem BoundaryOrder.of_cyclic (ho : BoundaryOrder z) {i j k : Fin n}
    (h : i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j) :
    0 < orient (z i) (z j) (z k) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ho h₁ h₂
  · rw [orient_cycle]
    exact ho h₁ h₂
  · rw [orient_cycle, orient_cycle]
    exact ho h₁ h₂

open Fin.NatCast

theorem BoundaryOrder.cyclic [NeZero n] (ho : BoundaryOrder z) (i : Fin n)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < n) :
    0 < orient (z i) (z (i + (a : Fin n))) (z (i + (b : Fin n))) := by
  apply ho.of_cyclic
  simp only [Fin.lt_def, Fin.val_add_eq_ite, Fin.val_cast_of_lt (hab.trans hb),
    Fin.val_cast_of_lt hb]
  split_ifs <;> omega

/-- The two sites strictly inside the same arc lie on the same side of the chord. -/
theorem BoundaryOrder.same_arc [NeZero n] (ho : BoundaryOrder z) (i : Fin n)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hbc : b < c) (hc : c < n) :
    0 < orient (z i) (z (i + (c : Fin n))) (z (i + (a : Fin n))) *
        orient (z i) (z (i + (c : Fin n))) (z (i + (b : Fin n))) := by
  apply mul_pos_of_neg_of_neg
  · rw [orient_swap, neg_lt_zero]
    exact ho.cyclic i ha hac hc
  · rw [orient_swap, neg_lt_zero]
    exact ho.cyclic i hb hbc hc

end Erdos1045
