module

public import Diameter.ConvexDirectionMoments
import Diameter.BuildAfterMatrixRoot50

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Perimeter Finset
open scoped Fin.NatCast ComplexConjugate

variable {n k : ℕ} [NeZero n] {i : Fin n} {q : Fin n → ℂ}
  {b p s e x α : ℝ}

/-- Zero-mean indicator of the arc when s = k/n. -/
def dirWeight (i : Fin n) (k : ℕ) (s : ℝ) (j : Fin n) : ℝ :=
  (if j ∈ arc i k then 1 else 0) - s

def dirSample (i : Fin n) (k : ℕ) (s b : ℝ) (q : Fin n → ℂ) (j : Fin n) : ℂ :=
  (dirWeight i k s j : ℂ) * (turn b * q j)

def dirValue (i : Fin n) (k : ℕ) (s e b : ℝ) (q : Fin n → ℂ) (j : Fin n) : ℝ :=
  dirWeight i k s j * (component b q j + e) + s * capW n k 1 * sin b

theorem dirWeight_sum (i : Fin n) (k : ℕ) (s : ℝ) (g : Fin n → ℝ) :
    ∑ j, dirWeight i k s j * g j = (∑ j ∈ arc i k, g j) - s * ∑ j, g j := by
  simp only [dirWeight, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← sum_filter,
    filter_mem_eq_inter, univ_inter, mul_sum]

theorem dirWeight_sum_sq (i : Fin n) (k : ℕ) (s : ℝ) (g : Fin n → ℝ) :
    ∑ j, dirWeight i k s j ^ 2 * g j =
    (1-2*s) * (∑ j ∈ arc i k, g j) + s^2 * ∑ j, g j := by
  have h (j : Fin n) : dirWeight i k s j ^ 2 =
      (1-2*s) * (if j ∈ arc i k then 1 else 0) + s^2 := by
    unfold dirWeight
    split <;> ring
  simp only [h, add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_add_distrib, ← mul_sum,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem dirWeight_zero (i : Fin n) (hk : k ≤ n) (hs : (n : ℝ)*s = k) :
    ∑ j, dirWeight i k s j = 0 := by
  have h := dirWeight_sum i k s (fun _ => 1)
  simp only [mul_one, sum_const, arc_card i hk, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith only [h,hs]

theorem dirWeight_norm_sq (i : Fin n) (hk : k ≤ n) (hs : (n : ℝ)*s = k) :
    ∑ j, dirWeight i k s j ^ 2 = k * (1-s) := by
  have h := dirWeight_sum_sq i k s (fun _ => 1)
  simp only [mul_one, sum_const, arc_card i hk, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h, ← hs]
  ring

theorem ArcFrame.sample_norm_sq (hq : ArcFrame i k q) (s b : ℝ) (j : Fin n) :
    ‖dirSample i k s b q j‖^2 = dirWeight i k s j ^ 2 := by
  rw [dirSample, norm_mul, norm_mul, norm_turn, hq.unit, one_mul, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem ArcFrame.sample_energy (hq : ArcFrame i k q) (hk : k ≤ n)
    (hs : (n : ℝ)*s = k) (b : ℝ) :
    ∑ j, ‖dirSample i k s b q j‖^2 = k * (1-s) := by
  simp_rw [hq.sample_norm_sq]
  exact dirWeight_norm_sq i hk hs

theorem ArcFrame.value_eq (hq : ArcFrame i k q) (b : ℝ) (he : e = (1-2*s)/(2*α))
    (j : Fin n) : dirValue i k s e b q j =
      tangentPrice α (dirSample i k s b q j) -
      (s*(1-s)/(2*α) - s * capW n k 1 * sin b) := by
  rw [tangentPrice, hq.sample_norm_sq, dirValue, he, dirSample, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, component]
  unfold dirWeight
  split <;> ring

theorem direction_eq_sample (w q : Fin n → ℂ) (u b : ℝ)
    (h : ∀ j, (u : ℂ) * displacement w 1 j / displacement w k i = q j) :
    direction w k i u 0 (turn b) = dirSample i k (k / (n : ℝ)) b q := by
  funext j
  rw [direction, h j, dirSample, dirWeight]
  simp only [Complex.ofReal_zero, zero_div, sub_zero, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_one]
  ring

end Erdos1045.Cone

