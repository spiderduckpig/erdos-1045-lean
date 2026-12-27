module

public import Diameter.Convex

@[expose] public section

noncomputable section

namespace Erdos1045

open scoped Real
open Fin.NatCast

/-- The principal directed turn from `u` to `v`, with the antipodal value `π`. -/
def planeTurn (u v : ℂ) : ℝ := ((v.arg : Real.Angle) - u.arg).toReal

theorem planeTurn_coe (u v : ℂ) :
    (planeTurn u v : Real.Angle) = v.arg - u.arg :=
  Real.Angle.coe_toReal _

theorem planeTurn_self (u : ℂ) : planeTurn u u = 0 := by
  rw [planeTurn, sub_self, Real.Angle.toReal_zero]

theorem planeTurn_neg {u : ℂ} (hu : u ≠ 0) : planeTurn u (-u) = π := by
  rw [planeTurn, Complex.arg_neg_coe_angle hu, add_sub_cancel_left,
    Real.Angle.toReal_pi]

theorem planeDet_sin {u v : ℂ} {t : ℝ}
    (ht : (t : Real.Angle) = v.arg - u.arg) :
    planeDet u v = ‖u‖ * ‖v‖ * Real.sin t := by
  have he := congrArg Real.Angle.sin ht
  rw [← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.Angle.sin_coe] at he
  rw [planeDet_arg, he]

/-- Positivity of the determinant fixes the branch once the turn lies
strictly between `-π` and `2π`. -/
theorem turn_bounds_of_det_pos {u v : ℂ} {t : ℝ}
    (ht : (t : Real.Angle) = v.arg - u.arg) (hd : 0 < planeDet u v)
    (hlo : -π < t) (hhi : t < 2 * π) : 0 < t ∧ t < π := by
  rw [planeDet_sin ht] at hd
  have hs := pos_of_mul_pos_right hd (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  constructor
  · exact lt_of_not_ge fun h => hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h hlo.le)
  · by_contra! h
    have hx := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (show t - 2 * π ≤ 0 by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at hx
    exact hs.not_ge hx

theorem planeTurn_pos {u v : ℂ} (hd : 0 < planeDet u v) :
    0 < planeTurn u v ∧ planeTurn u v < π := by
  have h := Real.Angle.toReal_mem_Ioc ((v.arg : Real.Angle) - u.arg)
  exact turn_bounds_of_det_pos (planeTurn_coe u v) hd h.1
    (h.2.trans_lt (by linarith only [Real.pi_pos]))

theorem planeTurn_eq {u v : ℂ} {t : ℝ}
    (ht : (t : Real.Angle) = v.arg - u.arg) (hlo : -π < t) (hhi : t ≤ π) :
    planeTurn u v = t := by
  rw [planeTurn, ← ht]
  exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hlo, hhi⟩

theorem complex_eq_norm_exp_of_angle {u : ℂ} {t : ℝ} (h : (t : Real.Angle) = u.arg) :
    u = (‖u‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have hc : Real.cos t = Real.cos u.arg := congrArg Real.Angle.cos h
  have hs : Real.sin t = Real.sin u.arg := congrArg Real.Angle.sin h
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs,
    Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.norm_mul_exp_arg_mul_I]

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- Chords at offset `k`, extended periodically to natural indices. -/
def boundaryChord (z : Fin n → ℂ) (k i : ℕ) : ℂ :=
  z ((i : Fin n) + (k : Fin n)) - z (i : Fin n)

theorem boundaryChord_period (z : Fin n → ℂ) (k i : ℕ) :
    boundaryChord z k (i + n) = boundaryChord z k i := by
  simp [boundaryChord, Nat.cast_add]

theorem boundaryChord_ne (hz : Function.Injective z) {k : ℕ}
    (hk : 0 < k) (hkn : k < n) (i : ℕ) : boundaryChord z k i ≠ 0 := by
  apply sub_ne_zero.mpr
  apply hz.ne
  intro he
  have h : (k : Fin n) = 0 := add_left_cancel (he.trans (add_zero (i : Fin n)).symm)
  have hv := congrArg Fin.val h
  rw [Fin.val_cast_of_lt hkn, Fin.val_zero] at hv
  exact hk.ne' hv

theorem boundaryChord_opposite (z : Fin n → ℂ) {k : ℕ} (h : k + k = n) (i : ℕ) :
    boundaryChord z k (i + k) = -boundaryChord z k i := by
  simp only [boundaryChord, Nat.cast_add, add_assoc, ← Nat.cast_add (R := Fin n) k k,
    h, Fin.natCast_self, add_zero, neg_sub]

theorem BoundaryOrder.fan_det (ho : BoundaryOrder z) (i : ℕ) {a b : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b < n) :
    0 < planeDet (boundaryChord z a i) (boundaryChord z b i) :=
  ho.cyclic (i : Fin n) ha hab hb

theorem BoundaryOrder.chord_det (ho : BoundaryOrder z) (i : ℕ) {r k : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) (hkn : r + k < n) :
    0 < planeDet (boundaryChord z k i) (boundaryChord z k (i + r)) := by
  have hp := ho.fan_det i (show 0 < k by omega) (show k < r + k by omega) hkn
  have hq : 0 ≤ planeDet (boundaryChord z r i) (boundaryChord z k i) := by
    rcases hrk.eq_or_lt with h | h
    · rw [h, planeDet, mul_comm, sub_self]
    · exact (ho.fan_det i hr h (by omega)).le
  have he : boundaryChord z k (i + r) = boundaryChord z (r + k) i - boundaryChord z r i := by
    simp only [boundaryChord, Nat.cast_add, add_assoc, sub_sub_sub_cancel_right]
  rw [he]
  have hsum := add_pos_of_pos_of_nonneg hp hq
  simp only [planeDet, Complex.sub_re, Complex.sub_im] at hsum ⊢
  linarith only [hsum]

end Erdos1045
