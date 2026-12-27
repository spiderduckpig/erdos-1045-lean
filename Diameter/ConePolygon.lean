module

public import Diameter.ConeObstruction
public import Diameter.Perimeter
public import Diameter.Convex
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Field
import Diameter.BuildGroup0059

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset
open scoped Fin.NatCast ComplexConjugate

theorem pair_le_sum {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {a b : ι} (hab : a ≠ b) : f a + f b ≤ ∑ i, f i := by
  classical
  have h : ∑ i ∈ ({a,b} : Finset ι), f i ≤ ∑ i, f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
  simpa [hab] using h

/-- Alignment deficit with respect to the reference vertices w. -/
def alignment {n : ℕ} (z w : Fin n → ℂ) : ℝ :=
  n * ((n : ℝ) - ∑ i, (conj (w i) * z i).re)

variable {m : ℕ} [NeZero m] {z w : Fin (2 * m) → ℂ}

/-- Discarding the phases of opposite chords can only decrease the deficit. -/
theorem alignment_ge_norm (hw : ∀ i, ‖w i‖ = 1) (hop : ∀ i, w (i + (m : Fin (2*m))) = -w i) :
    ((2*m : ℕ) : ℝ) * (∑ i, (1 - ‖z i - z (i + (m : Fin (2*m)))‖ / 2)) ≤ alignment z w := by
  let g := fun i => (conj (w i) * z i).re
  have hsum : ∑ i, g (i + (m : Fin (2*m))) = ∑ i, g i :=
    Fintype.sum_equiv (Equiv.addRight (m : Fin (2*m))) _ _ fun _ => rfl
  have hi (i : Fin (2*m)) : g i + g (i + (m : Fin (2*m))) ≤
      ‖z i - z (i + (m : Fin (2*m)))‖ := by
    have h := Complex.re_le_norm (conj (w i) * (z i - z (i + (m : Fin (2*m)))))
    rw [norm_mul, Complex.norm_conj, hw i, one_mul, mul_sub, Complex.sub_re] at h
    simpa only [g, hop i, map_neg, neg_mul, Complex.neg_re, sub_eq_add_neg] using h
  have h := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, hsum] at h
  unfold alignment
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change _ ≤ _ - ∑ i, g i
  linarith

theorem opposite_deficit (hf : Feasible z)
    (hw : ∀ i, ‖w i‖ = 1) (hop : ∀ i, w (i + (m : Fin (2*m))) = -w i) (i : Fin (2*m)) :
    ((2*m : ℕ) : ℝ) / 4 * (4 - ‖z i - z (i + (m : Fin (2*m)))‖ ^ 2) ≤ alignment z w := by
  have hm : 0 < m := NeZero.pos m
  have hne : i ≠ i + (m : Fin (2*m)) := by
    intro h
    have hz : (m : Fin (2*m)) = 0 := add_left_cancel (h.symm.trans (add_zero i).symm)
    have hv := congrArg Fin.val hz
    rw [Fin.val_cast_of_lt (by omega : m < 2 * m), Fin.val_zero] at hv
    omega
  have htwice : i + (m : Fin (2*m)) + (m : Fin (2*m)) = i := by
    rw [add_assoc, ← Nat.cast_add, ← two_mul, Fin.natCast_self, add_zero]
  have hp (j : Fin (2*m)) : 0 ≤ 1 - ‖z j - z (j + (m : Fin (2*m)))‖ / 2 :=
    by linarith [hf j (j + (m : Fin (2*m)))]
  have h := pair_le_sum hp hne
  rw [htwice, norm_sub_rev (z (i + (m : Fin (2*m))))] at h
  apply le_trans _ (alignment_ge_norm hw hop)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ((2*m : ℕ) : ℝ) by positivity)
  have hq := mul_nonneg (show 0 ≤ ((2*m : ℕ) : ℝ) by positivity)
    (sq_nonneg (2 - ‖z i - z (i + (m : Fin (2*m)))‖))
  nlinarith only [h', hq]

/-- The edge entropy and alignment tests exclude a directed diameter
of offset m+2 anywhere on the boundary. -/
theorem no_long_contact (hm : 8 ≤ m) (hf : Feasible z) (hi : Function.Injective z)
    (ho : BoundaryOrder z) (hw : ∀ i, ‖w i‖ = 1)
    (hop : ∀ i, w (i + (m : Fin (2*m))) = -w i)
    (hu : Perimeter.V z 1 1 ≤ 0.09)
    (hd : ((2*m : ℕ) : ℝ) * alignment z w ≤ 9.5)
    {i j : Fin (2*m)} (hij : (j - i).val = m + 2) : ‖z i - z j‖ ≠ 2 := by
  intro he
  let a := i + 1
  let b := i + ((m + 1 : ℕ) : Fin (2*m))
  have hj : j = i + ((m + 2 : ℕ) : Fin (2*m)) := by
    rw [← hij, Fin.cast_val_eq_self, add_sub_cancel]
  have hba : b = a + (m : Fin (2*m)) := by
    unfold a b
    rw [Nat.cast_add, Nat.cast_one]
    abel
  have hjb : j = b + 1 := by
    unfold b
    rw [hj, show m + 2 = m + 1 + 1 by omega, Nat.cast_add, Nat.cast_one, add_assoc]
  have hib : i ≠ b := by
    intro h
    have hz : ((m+1 : ℕ) : Fin (2*m)) = 0 :=
      add_left_cancel (h.symm.trans (add_zero i).symm)
    have hv := congrArg Fin.val hz
    rw [Fin.val_cast_of_lt (by omega : m + 1 < 2 * m), Fin.val_zero] at hv
    omega
  have hpos (k : Fin (2*m)) : 0 < Perimeter.X z 1 1 k :=
    Perimeter.X_pos hi zero_lt_one (by decide) (by omega) k
  have hcost := (pair_le_sum (fun k => Perimeter.phi_nonneg (hpos k)) hib).trans hu
  have hside := ho.same_arc i (a := 1) (b := m + 1) (c := m + 2) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [← hj, Nat.cast_one, orient_eq_im, orient_eq_im] at hside
  have hdef := opposite_deficit hf hw hop a
  rw [← hba] at hdef
  have hn : (16 : ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ 2*m by omega)
  have hedge (k : Fin (2*m)) : 0 < ‖z (k + 1) - z k‖ := by
    have hk := hpos k
    simp only [Perimeter.X, Nat.cast_one] at hk
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h, zero_div] at hk; exact lt_irrefl _ hk
  have hbd : 0 < ‖z b - z j‖ := by rw [norm_sub_rev, hjb]; exact hedge b
  have he' : ‖z j - z i‖ = 2 := (norm_sub_rev _ _).trans he
  apply (obstruction hn he' (hedge i) hbd (hf a j) (hf b i) hside.le hdef ?_).not_ge hd
  rw [norm_sub_rev (z b), hjb]
  simpa only [Perimeter.X, Perimeter.angle, Nat.cast_one, mul_one, Perimeter.phi, phi] using hcost

end Erdos1045.Cone
