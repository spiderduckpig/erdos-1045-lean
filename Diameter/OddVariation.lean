module

public import Diameter.Defs
public import Diameter.Convex
public import Diameter.OddProjection
public import Mathlib.Data.Finset.Max

/-!
# Perimeter and diameter of a polygon in boundary order

For each projection, start at a minimizing vertex. The projected heights
increase up to a maximizing vertex and decrease thereafter. The key local
test is an affine dependence of the four vertices of a convex quadrilateral.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset
open scoped Real Fin.NatCast

variable {n : ℕ}

/-- If the first vertex projects no higher than the third, one of the
other two vertices must also project no higher than the third. -/
theorem proj_quad (θ : ℝ) {a b c d : ℂ}
    (habc : 0 < orient a b c) (hacd : 0 < orient a c d) (hbcd : 0 < orient b c d)
    (hac : proj θ a ≤ proj θ c) : min (proj θ b) (proj θ d) ≤ proj θ c := by
  have he : orient a c d * (proj θ b - proj θ c) + orient a b c * (proj θ d - proj θ c) =
      orient b c d * (proj θ a - proj θ c) := by
    simp only [orient, planeDet, proj, Complex.sub_re, Complex.sub_im]
    ring
  by_contra! h
  have ⟨hb, hd⟩ := lt_min_iff.mp h
  have hp := add_pos (mul_pos hacd (sub_pos.mpr hb)) (mul_pos habc (sub_pos.mpr hd))
  rw [he] at hp
  exact (mul_nonpos_of_nonneg_of_nonpos hbcd.le (sub_nonpos.mpr hac)).not_gt hp

/-- Variation of the heights on a closed unimodal list, allowing ties. -/
theorem variation_eq_of_no_valley (f : ℕ → ℝ) (hf : f n = f 0)
    (hmin : ∀ k, f 0 ≤ f k) {m : ℕ} (hm : m < n)
    (hmax : ∀ k < n, f k ≤ f m)
    (h : ∀ b c d, 0 < b → b < c → c < d → d < n → min (f b) (f d) ≤ f c) :
    (∑ k ∈ range n, |f (k+1) - f k|) = 2 * (f m - f 0) := by
  have hinc : ∀ k ∈ range m, |f (k+1) - f k| = f (k+1) - f k := by
    intro k hk
    have hk' := mem_range.mp hk
    apply abs_of_nonneg
    apply sub_nonneg.mpr
    by_cases h0 : k = 0
    · rw [h0]
      exact hmin _
    by_cases he : k+1 = m
    · rw [he]
      exact hmax k (by omega)
    have h' := h k (k+1) m (by omega) (by omega) (by omega) hm
    rwa [min_eq_left (hmax k (by omega))] at h'
  have hdec : ∀ k ∈ Ico m n, |f (k+1) - f k| = -(f (k+1) - f k) := by
    intro k hk
    have ⟨hmk, hkn⟩ := mem_Ico.mp hk
    apply abs_of_nonpos
    apply sub_nonpos.mpr
    by_cases he : k+1 = n
    · rw [he, hf]
      exact hmin k
    by_cases h0 : m = 0
    · have h' := hmax (k+1) (by omega)
      rw [h0] at h'
      exact h'.trans (hmin k)
    by_cases hmk' : m = k
    · rw [← hmk']
      exact hmax _ (by omega)
    have h' := h m k (k+1) (by omega) (by omega) (by omega) (by omega)
    rwa [min_eq_right (hmax (k+1) (by omega))] at h'
  rw [← sum_range_add_sum_Ico _ hm.le, sum_congr rfl hinc, sum_congr rfl hdec,
    sum_range_sub, sum_neg_distrib, sum_Ico_sub f hm.le, hf]
  ring

variable [NeZero n] {z : Fin n → ℂ}

theorem proj_no_valley (ho : BoundaryOrder z) (θ : ℝ) (i : Fin n)
    (hi : ∀ j, proj θ (z i) ≤ proj θ (z j)) {b c d : ℕ}
    (hb : 0 < b) (hbc : b < c) (hcd : c < d) (hd : d < n) :
    min (proj θ (z (i + (b : Fin n)))) (proj θ (z (i + (d : Fin n)))) ≤
      proj θ (z (i + (c : Fin n))) := by
  refine proj_quad θ (ho.cyclic i hb hbc (by omega))
    (ho.cyclic i (by omega) hcd hd) ?_ (hi _)
  have h := ho.cyclic (i + (b : Fin n)) (a := c-b) (b := d-b)
    (by omega) (by omega) (by omega)
  rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hbc.le,
    add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (hbc.trans hcd).le] at h
  exact h

/-- The projected variation equals twice the projected width. -/
theorem exists_proj_width (ho : BoundaryOrder z) (θ : ℝ) :
    ∃ i j : Fin n, (∑ k, |proj θ (z (k + 1) - z k)|) = 2 * proj θ (z j - z i) := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun k => proj θ (z k)) univ_nonempty
  let f (k : ℕ) := proj θ (z (i + (k : Fin n)))
  have hf : f n = f 0 := by simp [f]
  have hmin : ∀ k, f 0 ≤ f k := by
    intro k
    simp only [f, Nat.cast_zero, add_zero]
    exact hi _ (mem_univ _)
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range n) f (nonempty_range_iff.mpr (NeZero.ne n))
  have he := variation_eq_of_no_valley f hf hmin (mem_range.mp hm)
    (fun k hk => hmax k (mem_range.mpr hk))
    (fun _ _ _ hb hbc hcd hd => proj_no_valley ho θ i (fun j => hi j (mem_univ _)) hb hbc hcd hd)
  refine ⟨i, i + (m : Fin n), ?_⟩
  calc
    _ = ∑ k ∈ range n, |f (k+1) - f k| := by
      rw [← Fin.sum_univ_eq_sum_range]
      symm
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
      intro k
      change |f (k.val + 1) - f k.val| = |proj θ (z (i + k + 1) - z (i+k))|
      simp only [f, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self, ← add_assoc, proj_sub]
    _ = _ := by rw [he, proj_sub]; simp [f]

theorem proj_variation_le (ho : BoundaryOrder z) (hf : Feasible z) (θ : ℝ) :
    (∑ k, |proj θ (z (k + 1) - z k)|) ≤ 4 := by
  obtain ⟨i, j, h⟩ := exists_proj_width ho θ
  rw [h]
  linarith only [(proj_le_norm θ _).trans (hf j i)]

/-- Reinhardt's polygon perimeter bound in the diameter-two normalization. -/
theorem perimeter_le (ho : BoundaryOrder z) (hf : Feasible z) :
    (∑ i, ‖z (i + 1) - z i‖) ≤ 4 * n * Real.sin (π / (2 * n)) :=
  norm_sum_le_of_proj (fun i => z (i+1) - z i) (by norm_num) (proj_variation_le ho hf)

end Erdos1045.OddCase
