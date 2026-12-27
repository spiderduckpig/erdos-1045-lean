module

public import Diameter.Convex
public import Diameter.SaturationEquilibrium
import Diameter.BuildAfterConeAngleTest

/-! # The positive pairs of a boundary equilibrium cannot all share a site -/

@[expose] public section

namespace Erdos1045

open Finset

variable {n : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- At a site immediately following the center of a putative star, the
imaginary components of the terms contributed by the other sites have
one strict sign after multiplication by the radial vector. -/
theorem Equilibrium.nonstar (h : Equilibrium z μ) (hi : Function.Injective z)
    (ho : BoundaryOrder z) (hn : 3 ≤ n) (i : Fin n) :
    ∃ a b, 0 < μ a b ∧ a ≠ i ∧ b ≠ i := by
  have hz : NeZero n := ⟨by omega⟩
  let a := i+1
  have h₁ : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have ha : a ≠ i := by
    intro h
    have he : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    rw [he,Fin.val_zero] at h₁
    contradiction
  by_contra hh
  let g := fun j =>
    (((1 - μ a j : ℝ) : ℂ) / (z a - z j) * (z a - z i)).im
  have hsum : ∑ j, g j = 0 := by
    unfold g
    rw [← Complex.im_sum, ← sum_mul, h.balance, zero_mul, Complex.zero_im]
  have hpos : ∀ j, j ≠ a → j ≠ i → 0 < g j := by
    intro j hja hji
    have hw : μ a j = 0 := le_antisymm
      (le_of_not_gt (fun hp => hh ⟨a,j,hp,ha,hji⟩)) (h.nonneg _ _)
    have hccw : 0 < orient (z i) (z a) (z j) := by
      apply ho.of_cyclic
      have hv : a.val = if n ≤ i.val + 1 then i.val + 1 - n else i.val + 1 := by
        unfold a
        rw [Fin.val_add_eq_ite, h₁]
      split_ifs at hv <;> omega
    have he : ((z a - z i) / (z a - z j)).im =
        orient (z i) (z a) (z j) / Complex.normSq (z a - z j) := by
      rw [Complex.div_im, ← sub_div]
      congr 1
      simp only [orient,planeDet,Complex.sub_re,Complex.sub_im]
      ring
    have hp := div_pos hccw (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hi.ne hja.symm)))
    unfold g
    rw [hw,sub_zero,Complex.ofReal_one,div_mul_eq_mul_div,one_mul,he]
    exact hp
  have hnonneg (j : Fin n) (_ : j ∈ univ) : 0 ≤ g j := by
    by_cases hja : j = a
    · subst j
      simp [g]
    by_cases hji : j = i
    · subst j
      have hne := sub_ne_zero.mpr (hi.ne ha)
      unfold g
      rw [div_mul_cancel₀ _ hne,Complex.ofReal_im]
    exact (hpos j hja hji).le
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,i} : Finset (Fin n)).card < (univ : Finset (Fin n)).card by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt card_le_two hn)
  simp only [mem_insert,mem_singleton,not_or] at hj
  exact (sum_pos' hnonneg ⟨j,mem_univ _,hpos j hj.1 hj.2⟩).ne' hsum

end Erdos1045
