module

public import Diameter.Defs
public import Diameter.IntervalAggregate

@[expose] public section

noncomputable section

namespace Erdos1045.GridAngle

open Real Cone Finset
open scoped ComplexConjugate Fin.NatCast

variable {n k : ℕ} [NeZero n]

/-- Reflect the edge indices in the midpoint of the arc from zero to k. -/
def mirror (n k : ℕ) [NeZero n] : Equiv.Perm (Fin n) where
  toFun j := ((k-1 : ℕ) : Fin n) - j
  invFun j := ((k-1 : ℕ) : Fin n) - j
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

theorem mirror_mem (hk : k < n) (j : Fin n) :
    (mirror n k j).val < k ↔ j.val < k := by
  have h (i : Fin n) (hi : i.val < k) : (mirror n k i).val < k := by
    have he : (((k-1 : ℕ) : Fin n)).val = k-1 := Fin.val_cast_of_lt (by omega)
    have hl : i ≤ ((k-1 : ℕ) : Fin n) := by rw [Fin.le_def, he]; omega
    change (((k-1 : ℕ) : Fin n) - i).val < k
    rw [Fin.sub_val_of_le hl, he]
    omega
  refine ⟨fun hj ↦ ?_, h j⟩
  have hh := h (mirror n k j) hj
  change ((mirror n k).symm (mirror n k j)).val < k at hh
  rwa [Equiv.symm_apply_apply] at hh

theorem conj_basis (hl : 1 ≤ k) :
    conj (basis n k) = basis n k * regular n ((k-1 : ℕ) : Fin n) := by
  have hne : regular n (k : Fin n) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_regular]; norm_num)
  have ha : ((k-1 : ℕ) : Fin n) + 1 = (k : Fin n) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun x : ℕ ↦ (x : Fin n)) (Nat.sub_add_cancel hl)
  have hb : regular n ((k-1 : ℕ) : Fin n) * regular n 1 = regular n (k : Fin n) := by
    rw [← regular_add, ha]
  rw [basis, map_div₀, map_sub, map_sub, map_one, ← mul_div_mul_right _ _ hne,
    sub_mul, sub_mul, one_mul, Complex.conj_mul', norm_regular]
  have hc : conj (regular n 1) * regular n (k : Fin n) = regular n ((k-1 : ℕ) : Fin n) := by
    rw [← hb, mul_left_comm, Complex.conj_mul', norm_regular]
    simp
  rw [hc, div_mul_eq_mul_div, Complex.ofReal_one, one_pow]
  have he : (regular n 1 - 1) * regular n ((k-1 : ℕ) : Fin n) =
      -(regular n ((k-1 : ℕ) : Fin n) - regular n (k : Fin n)) := by
    rw [sub_mul, one_mul, mul_comm, hb, neg_sub]
  rw [he, ← neg_sub (regular n (k : Fin n)) 1, neg_div, div_neg]

theorem mirror_coeff (hl : 1 ≤ k) (hk : k < n) (b : ℝ) (j : Fin n) :
    priceCoeff k b true (mirror n k j) = priceCoeff k b false j := by
  have hr : conj (basis n k) * conj (regular n (mirror n k j)) = basis n k * regular n j := by
    rw [conj_basis hl, mul_assoc, conj_regular, ← regular_add]
    change basis n k * regular n (((k-1 : ℕ) : Fin n) + -(((k-1 : ℕ) : Fin n) - j)) = _
    rw [← sub_eq_add_neg, sub_sub_cancel]
  simp only [priceCoeff, flip, ite_true, Bool.false_eq_true, ite_false, mirror_mem hk, hr]

theorem price_reflect {α E V R b : ℝ} (hl : 1 ≤ k) (hk : k < n)
    (h : Support (n := n) (priceCoeff k b false) α E V R b) (v : Bool) :
    Support (n := n) (priceCoeff k b v) α E V R b := by
  cases v
  · exact h
  · exact h.reindex (mirror n k) (mirror_coeff hl hk b)

end Erdos1045.GridAngle
