module

public import Diameter.Defs
public import Diameter.SecantPriceTable
public import Diameter.SecantReference
public import Diameter.MatrixRegular
import Diameter.BuildAfterFiltersWord

/-!
# Interval evaluation of the closed auxiliary polygon
-/

@[expose] public section

namespace Erdos1045.Secant

namespace Price.Tick

def box (g : ℕ) (v : Tick) : CQI :=
  ⟨QI.around (v.x / (g : ℚ)) (1 / g), QI.around (v.y / (g : ℚ)) (1 / g)⟩

theorem box_holds {g : ℕ} {v : Tick} {z : ℂ} (hg : 0 < g)
    (h : v.Near (g * z) 1) : (v.box g).Holds z := by
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have aux {a : ℝ} {b : ℤ} (h : |g * a - (b : ℝ)| ≤ 1) :
      (QI.around (b / (g : ℚ)) (1 / g)).Holds a := by
    rw [QI.holds_around, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast, sub_div' hg'.ne', abs_div, abs_of_pos hg']
    exact div_le_div_of_nonneg_right (by rwa [mul_comm a]) hg'.le
  simp only [Near, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, add_zero] at h
  exact ⟨aux h.1, aux h.2⟩

end Price.Tick

namespace ReferenceBoxes

open SecantMatrix.Enclosure.Regular Finset

variable {m : ℕ} [NeZero m] {t : ℕ} {s : Fin (2*m) → Bool}

def amp (m t : ℕ) : QI :=
  (QI.scale 2 (QI.point 1 - cos m t) / eps m t).round den

theorem amp_holds (he : (eps m t).Away) :
    (amp m t).Holds (2 * m * Real.tan (step m / 2)) := by
  have h := (((QI.holds_point 1).sub (phase_first m t).1).scale 2).div (eps_holds m t) he
  rw [Rat.cast_ofNat, Rat.cast_one, ← amplitude m, mul_div_cancel_left₀ _
    (epsilon_pos m).ne'] at h
  exact h.round den den_pos

def q (s : Fin (2*m) → Bool) (t : ℕ) (i : Fin m) : QI :=
  if s (slot i) then amp m t else -amp m t

theorem q_holds (he : (eps m t).Away) (i : Fin m) : (q s t i).Holds (forced s i) := by
  rw [q, forced, sign]
  split
  · rw [mul_one]
    exact amp_holds he
  · rw [mul_neg_one]
    exact (amp_holds he).neg

def average (m : ℕ) (z : CQI) : CQI := z.scale (QI.point (1 / m))

theorem average_holds {a : CQI} {z : ℂ} (m : ℕ) (h : a.Holds z) :
    (average m a).Holds (z / m) := by
  have hh := h.scale (QI.holds_point (1 / (m : ℚ)))
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast, one_div (m : ℂ), inv_mul_eq_div] at hh
  exact hh

def coefficient (s : Fin (2*m) → Bool) (t : ℕ) : CQI :=
  average m (CQI.sum univ (fun i ↦ (midpoints t i).conj.scale (q s t i)))

theorem coefficient_holds (he : (eps m t).Away) :
    (coefficient s t).Holds (coeff (forced s)) :=
  average_holds m (CQI.holds_sum (fun i _ ↦ (midpoints_hold t i).conj.scale (q_holds he i)))

def transversePart (s : Fin (2*m) → Bool) (t : ℕ) (i : Fin m) : QI :=
  QI.scale 2 (coefficient s t * midpoints t i).im

theorem transversePart_holds (he : (eps m t).Away) (i : Fin m) :
    (transversePart s t i).Holds (freePart (forced s) i) := by
  have h := (((coefficient_holds (s := s) he).mul (midpoints_hold t i)).2).scale 2
  rw [Rat.cast_ofNat] at h
  exact h

def d (s : Fin (2*m) → Bool) (t : ℕ) (i : Fin m) : CQI :=
  (midpoints t i).scale (eps m t) * ⟨q s t i, transversePart s t i⟩

theorem d_holds (he : (eps m t).Away) (i : Fin m) :
    (d s t i).Holds (centerStep (forced s) i) := by
  refine ((midpoints_hold t i).scale (eps_holds m t)).mul ?_
  simp only [CQI.Holds, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  exact ⟨q_holds he i, transversePart_holds he i⟩

def partialSum (s : Fin (2*m) → Bool) (t : ℕ) (i : Fin m) : CQI :=
  CQI.sum (Iio i) (d s t)

theorem partialSum_holds (he : (eps m t).Away) (i : Fin m) :
    (partialSum s t i).Holds (primitive (centerStep (forced s)) i) :=
  CQI.holds_sum (fun j _ ↦ d_holds he j)

def displacement (s : Fin (2*m) → Bool) (t : ℕ) (i : Fin m) : CQI :=
  partialSum s t i - average m (CQI.sum univ (partialSum s t))

theorem displacement_holds (he : (eps m t).Away) (i : Fin m) :
    (displacement s t i).Holds (centered (centerStep (forced s)) i) :=
  (partialSum_holds he i).sub
    (average_holds m (CQI.holds_sum (fun j _ ↦ partialSum_holds he j)))

def vertex (s : Fin (2*m) → Bool) (t : ℕ) (j : Fin (2*m)) : CQI :=
  vertices t j + displacement s t (halfIndex j)

theorem vertex_holds (he : (eps m t).Away) (j : Fin (2*m)) :
    (vertex s t j).Holds (reference s j) :=
  (vertices_hold t j).add (displacement_holds he _)

end ReferenceBoxes

end Erdos1045.Secant
