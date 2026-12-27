module

public import Diameter.ConvexSmallMoments

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps

open Real Perimeter Finset
open scoped Fin.NatCast ComplexConjugate

variable {n k : ℕ} [NeZero n] {i : Fin n} {q : Fin n → ℂ} {s d L : ℝ}

def centered (i : Fin n) (k : ℕ) (s d b : ℝ) (q : Fin n → ℂ) (j : Fin n) : ℂ :=
  turn b * ((dirWeight i k s j : ℂ) * q j - d)

theorem centered_direction (w q : Fin n → ℂ) (u b : ℝ)
    (h : ∀ j, (u : ℂ) * displacement w 1 j / displacement w k i = q j) :
    direction w k i u u (turn b) =
      centered i k (k/(n : ℝ)) (u/n) b q := by
  funext j
  rw [direction, h j, centered, dirWeight]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

theorem Edges.centered_norm (hq : Edges i k q) (s d b : ℝ) (j : Fin n) :
    ‖centered i k s d b q j‖^2 = dirWeight i k s j ^ 2 + d^2 -
      2*d*(dirWeight i k s j * (q j).re) := by
  have hc : ‖q j‖^2 = 1 := by rw [hq.unit, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hc
  rw [centered, norm_mul, norm_turn, one_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith only [congrArg (fun t : ℝ => (dirWeight i k s j)^2*t) hc]

theorem Edges.centered_energy (hq : Edges i k q) (hk : 0 < k) (hkn : k ≤ n)
    (hs : (n : ℝ)*s = k) (hd : (n : ℝ)*d = arcU n k) (b : ℝ) :
    ∑ j, ‖centered i k s d b q j‖^2 = k*(1-s) - arcU n k*d := by
  simp_rw [hq.centered_norm]
  rw [sum_sub_distrib, sum_add_distrib, dirWeight_norm_sq i hkn hs, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    dirWeight_sum i k s (fun j => (q j).re),
    ← Complex.re_sum, ← Complex.re_sum, hq.inside_eq hk, hq.total, Complex.ofReal_re,
    Complex.zero_re, ← hd]
  ring

theorem Edges.tangent (hq : Edges i k q) (hL : 0 < L) (s d b : ℝ) (j : Fin n) :
    value i k s (cos b) (sin b+2*L*d) (L*(1-2*s)) d q j =
    tangentPrice (1/(2*L)) (centered i k s d b q j) - L*(s*(1-s)-d^2) := by
  have h : 1 / (2 * (1 / (2*L))) = L := by field_simp
  rw [tangentPrice, hq.centered_norm, div_eq_mul_one_div, h]
  simp only [centered, turn, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, value, lin, dirWeight]
  split <;> ring

end Erdos1045.Cone.SmallCaps

