module

public import Diameter.Convex
public import Diameter.Word
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Diameter.BuildAfterConePolygon

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- A zero-sum list is the list of forward differences of a cyclic list. -/
theorem cyclic_primitive {A : Type*} [AddCommGroup A] (f : Fin n → A)
    (h : ∑ r, f r = 0) : ∃ H : Fin n → A, ∀ r, H (r + 1) - H r = f r := by
  let s (k : ℕ) := ∑ j ∈ range k, f (j : Fin n)
  have hs : s n = 0 := by
    unfold s
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [Fin.cast_val_eq_self] using h
  refine ⟨fun i => s i.val, ?_⟩
  intro r
  have he : s (r + 1).val = s (r.val + 1) := by
    by_cases hr : r.val + 1 < n
    · rw [Fin.val_add_one_of_lt' hr]
    have hrn : r.val + 1 = n := by omega
    have ha : r + 1 = 0 := by
      have hc := congrArg (fun k : ℕ => (k : Fin n)) hrn
      simpa only [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self, Fin.natCast_self] using hc
    rw [ha, Fin.val_zero, hrn, hs]
    simp [s]
  change s (r + 1).val - s r.val = f r
  rw [he]
  simp [s, sum_range_succ]

private theorem between_det {e a b c : ℂ} (hea : 0 < planeDet e a)
    (heb : 0 < planeDet e b) (hec : 0 < planeDet e c)
    (hab : 0 < planeDet a b) (hbc : 0 < planeDet b c) : 0 < planeDet a c := by
  have he : planeDet e b * planeDet a c =
      planeDet e c * planeDet a b + planeDet e a * planeDet b c := by
    unfold planeDet
    ring
  exact pos_of_mul_pos_right (he.symm ▸ add_pos (mul_pos hec hab) (mul_pos hea hbc)) heb.le

/-- It suffices to check strict left-hand support on each side. -/
theorem boundaryOrder_of_sides {q : Fin n → ℂ}
    (hs : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < orient (q i) (q (i + 1)) (q j)) :
    BoundaryOrder q := by
  intro i j k hij hjk
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have hi : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt' (by omega)
    by_cases he : j = i + 1
    · subst j
      exact hs i k (by omega) (by omega)
    have hk : k ≠ 0 := by intro h; subst k; exact (Fin.zero_le j).not_gt hjk
    have hp := Fin.val_sub_one_of_ne_zero hk
    have hs' : 0 < orient (q i) (q (k - 1)) (q k) := by
      rw [orient_cycle]
      simpa only [sub_add_cancel] using hs (k - 1) i (by omega)
        (by rw [sub_add_cancel]; omega)
    by_cases hj : j = k - 1
    · rw [hj]
      exact hs'
    exact between_det (hs i j hij.ne' he) (hs i (k - 1) (by omega) (by omega))
      (hs i k (by omega) (by omega)) (ih (k - 1) (by omega) (by omega)) hs'

variable {m : ℕ} [NeZero m]

private theorem half_det_pos {e : Fin (2 * m) → ℂ}
    (hanti : ∀ r, e (r + Word.half m) = -e r)
    (hdet : ∀ r s, r < s → s.val < m → 0 < planeDet (e r) (e s))
    (r : Fin (2 * m)) (k : ℕ) (hk : 0 < k) (hkm : k < m) :
    0 < planeDet (e r) (e (r + (k : Fin (2 * m)))) := by
  let s := r + (k : Fin (2 * m))
  have hs : s.val = if 2 * m ≤ r.val + k then r.val + k - 2 * m else r.val + k := by
    unfold s
    rw [Fin.val_add_eq_ite, Fin.val_cast_of_lt (by omega : k < 2 * m)]
  have hrh := Word.val_add_half r
  have hsh := Word.val_add_half s
  change 0 < planeDet (e r) (e s)
  by_cases hr : r.val < m
  · by_cases h : s.val < m
    · exact hdet r s (by split_ifs at hs <;> omega) h
    have ht := hdet (s + Word.half m) r (by split_ifs at hs hsh <;> omega) hr
    rw [hanti] at ht
    simp only [planeDet, Complex.neg_re, Complex.neg_im] at ht ⊢
    linarith only [ht]
  · by_cases h : s.val < m
    · have ht := hdet s (r + Word.half m) (by split_ifs at hs hrh <;> omega)
        (by split_ifs at hrh; omega)
      rw [hanti] at ht
      simp only [planeDet, Complex.neg_re, Complex.neg_im] at ht ⊢
      linarith only [ht]
    have ht := hdet (r + Word.half m) (s + Word.half m)
      (by split_ifs at hs hrh hsh <;> omega) (by have hslt := s.isLt; split_ifs at hsh; omega)
    rw [hanti, hanti] at ht
    simpa only [planeDet, Complex.neg_re, Complex.neg_im, neg_mul_neg] using ht

private theorem second_half_det {e : Fin (2 * m) → ℂ}
    (hanti : ∀ r, e (r + Word.half m) = -e r)
    (hdet : ∀ r s, r < s → s.val < m → 0 < planeDet (e r) (e s))
    (r : Fin (2 * m)) (k : ℕ) (hk : m < k) (hkm : k < 2 * m) :
    planeDet (e r) (e (r + (k : Fin (2 * m)))) < 0 := by
  have ht := half_det_pos hanti hdet r (k - m) (by omega) (by omega)
  have hh : (m : Fin (2 * m)) = Word.half m :=
    Fin.ext (Fin.val_cast_of_lt (by omega : m < 2 * m))
  have he : (k : Fin (2 * m)) = ((k - m : ℕ) : Fin (2 * m)) + Word.half m := by
    rw [← hh, ← Nat.cast_add, Nat.sub_add_cancel hk.le]
  rw [he, ← add_assoc, hanti]
  simp only [planeDet, Complex.neg_re, Complex.neg_im] at ht ⊢
  linarith only [ht]

private theorem side_det_pos {q e : Fin (2 * m) → ℂ}
    (hanti : ∀ r, e (r + Word.half m) = -e r)
    (hdet : ∀ r s, r < s → s.val < m → 0 < planeDet (e r) (e s))
    (hd : ∀ r, q (r + 1) - q r = e r) (r : Fin (2 * m)) (k : ℕ)
    (hk : 1 < k) (hkm : k < 2 * m) :
    0 < orient (q r) (q (r + 1)) (q (r + (k : Fin (2 * m)))) := by
  let f (j : ℕ) := planeDet (e r) (q (r + (j : Fin (2 * m))) - q r)
  have step (j : ℕ) : f (j + 1) - f j = planeDet (e r) (e (r + (j : Fin (2 * m)))) := by
    rw [← hd (r + (j : Fin (2 * m)))]
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc, planeDet, Complex.sub_re,
      Complex.sub_im]
    ring
  rw [orient, hd]
  change 0 < f k
  by_cases h : k ≤ m
  · have ht : 0 < ∑ j ∈ Ico 1 k, (f (j + 1) - f j) := by
      apply sum_pos _ (nonempty_Ico.mpr hk)
      intro j hj
      obtain ⟨hj, hj'⟩ := mem_Ico.mp hj
      rw [step]
      exact half_det_pos hanti hdet r j hj (hj'.trans_le h)
    have h1 : f 1 = 0 := by
      unfold f
      rw [Nat.cast_one, hd, planeDet, mul_comm, sub_self]
    rwa [sum_Ico_sub _ hk.le, h1, sub_zero] at ht
  · have ht : (∑ j ∈ Ico k (2 * m), (f (j + 1) - f j)) < 0 := by
      apply sum_neg _ (nonempty_Ico.mpr hkm)
      intro j hj
      obtain ⟨hj, hj'⟩ := mem_Ico.mp hj
      rw [step]
      exact second_half_det hanti hdet r j (by omega) hj'
    have h0 : f (2 * m) = 0 := by simp [f, planeDet]
    rwa [sum_Ico_sub _ hkm.le, h0, zero_sub, neg_lt_zero] at ht

/-- A centrally symmetric sequence of edges ordered strictly through a
half turn closes up to give a strictly convex counterclockwise polygon. -/
theorem exists_polygon_of_half_turn (e : Fin (2 * m) → ℂ)
    (hanti : ∀ r, e (r + Word.half m) = -e r)
    (hdet : ∀ r s, r < s → s.val < m → 0 < planeDet (e r) (e s)) :
    ∃ q : Fin (2 * m) → ℂ, BoundaryOrder q ∧ ∀ r, q (r + 1) - q r = e r := by
  have hsum : ∑ r, e r = 0 := by
    have ht := Equiv.sum_comp (Equiv.addRight (Word.half m)) e
    simp only [Equiv.coe_addRight, hanti, sum_neg_distrib] at ht
    have he : (2 : ℂ) * ∑ r, e r = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero, ht]
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  obtain ⟨q,hq⟩ := cyclic_primitive e hsum
  refine ⟨q, boundaryOrder_of_sides ?_, hq⟩
  intro r s hne hne'
  have hk : 1 < (s - r).val := by
    by_contra! h
    have hcast := Fin.cast_val_eq_self (s - r)
    rcases (show (s - r).val = 0 ∨ (s - r).val = 1 by omega) with ht | ht
    · rw [ht, Nat.cast_zero] at hcast
      exact hne (sub_eq_zero.mp hcast.symm)
    · rw [ht, Nat.cast_one] at hcast
      exact hne' (by rw [hcast, add_sub_cancel])
  have hh := side_det_pos hanti hdet hq r (s - r).val hk (s - r).isLt
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at hh

end Erdos1045
