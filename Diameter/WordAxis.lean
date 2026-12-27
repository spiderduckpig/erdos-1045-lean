module

public import Diameter.WordTarget
import Diameter.BuildAfterFrozenRigidity

/-!
# The sign of a horizontal opposite chord

The difference of the oriented and reflected correlations detects
a strictly positive vertical component in the first half of the
diagonal list. Boundary order then forces a horizontal first chord
to point right.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ}

theorem Gauge.positive_diagonal (hg : Gauge z) (hm : 2 ≤ m) (ho : BoundaryOrder z)
    (hi : (diagonal z 0).im = 0) : 0 < (diagonal z 0).re := by
  have he : (correlation z).re = ‖correlation z‖ := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hg.correlation_eq_norm
  have hlt := (Complex.re_le_norm _).trans_lt (correlation_strict hm ho)
  rw [← he, reflectedCorrelation_half, correlation_half, Complex.re_sum, Complex.re_sum] at hlt
  by_contra! hn
  apply hlt.not_ge
  refine sum_le_sum fun i hm' => ?_
  by_cases hz : i = 0
  · simp [hz, hi]
  have hpos : 0 < i := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hz)
  have hd := det_diagonal_pos ho hpos hm'
  have hr := det_regular_pos hpos hm'
  rw [planeDet, hi, zero_mul, sub_zero] at hd
  rw [planeDet, regular_zero, Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero] at hr
  have hneg : (diagonal z i).im < 0 := by
    by_contra! h
    exact hd.not_ge (mul_nonpos_of_nonpos_of_nonneg hn h)
  rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith only [mul_neg_of_neg_of_pos hneg hr]

/-- Reflection in the real axis and a diameter at zero determine its
orientation exactly, without an angular size hypothesis. -/
theorem Description.first_diameter (d : Description z) (hm : 2 ≤ m) :
    z 0 - z (half m) = 2 := by
  have h : conj (diagonal z 0) = diagonal z 0 := by
    rw [diagonal, map_sub, ← d.reversal, ← d.reversal, neg_zero, zero_add, neg_half]
  have hi : (diagonal z 0).im = 0 := by
    have he := congrArg Complex.im h
    rw [Complex.conj_im] at he
    linarith
  have hp := d.realization.gauge.positive_diagonal hm d.realization.order hi
  have hr : diagonal z 0 = ((diagonal z 0).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, hi])
  have hnorm : ‖diagonal z 0‖ = 2 := d.realization.contacts.opposite 0
  have hr' : (diagonal z 0).re = 2 := by
    calc
      _ = ‖((diagonal z 0).re : ℂ)‖ := (Complex.norm_of_nonneg hp.le).symm
      _ = _ := (congrArg norm hr.symm).trans hnorm
  have hx := hr.trans (congrArg Complex.ofReal hr')
  simpa [diagonal] using hx

end Erdos1045.Word
