module

public import Diameter.ConvexSmallMax

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps

open Real Perimeter Finset
open scoped Fin.NatCast

variable {n k : ℕ} {i : Fin n} {q : Fin n → ℂ} {P Q y : ℝ}

theorem arcU_eq (n : ℕ) (hk : 0 < k) : (k : ℝ) * capW n k 1 = arcU n k := by
  rw [capW, one_mul, one_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]
  rfl

theorem arcU₂_eq (n : ℕ) (hk : 0 < k) : (k : ℝ) * capW n k 2 = arcU₂ n k := by
  rw [capW, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]
  have h : 2*angle n k = angle n (2*k) := by unfold angle; push_cast; ring
  have h' : 2*angle n 1 = angle n 2 := by unfold angle; push_cast; ring
  rw [h,h']
  rfl

theorem lin_sum {A : Finset (Fin n)} (h : ∑ j ∈ A, q j = (y : ℂ)) (P Q : ℝ) :
    ∑ j ∈ A, lin P Q q j = -Q*y := by
  unfold lin
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← Complex.im_sum, ← Complex.re_sum, h,
    Complex.ofReal_im, Complex.ofReal_re]
  ring

theorem lin_sq_sum {A : Finset (Fin n)} (hu : ∀ j, ‖q j‖ = 1)
    (h : ∑ j ∈ A, q j^2 = (y : ℂ)) (P Q : ℝ) :
    ∑ j ∈ A, (lin P Q q j)^2 = A.card * ((P*P+Q*Q)/2) + (Q*Q-P*P)/2*y := by
  have he (j : Fin n) : (lin P Q q j)^2 = (P*P+Q*Q)/2 +
      (Q*Q-P*P)/2 * (q j^2).re - P*Q * (q j^2).im := by
    have hc : ‖q j‖^2 = 1 := by rw [hu,one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hc
    rw [lin, pow_two (q j), Complex.mul_re, Complex.mul_im]
    linarith only [congrArg (fun t : ℝ => (P*P+Q*Q)*t) hc]
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum,
    ← Complex.re_sum, ← Complex.im_sum, h, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, sub_zero]

variable [NeZero n] {s d : ℝ}

theorem Edges.inside_eq (hq : Edges i k q) (hk : 0 < k) :
    ∑ j ∈ arc i k, q j = (arcU n k : ℂ) := by rw [hq.inside, arcU_eq n hk]

theorem Edges.inside_sq_eq (hq : Edges i k q) (hk : 0 < k) :
    ∑ j ∈ arc i k, q j ^ 2 = (arcU₂ n k : ℂ) := by rw [hq.squareInside, arcU₂_eq n hk]

theorem Edges.lin_zero (hq : Edges i k q) (P Q : ℝ) : ∑ j, lin P Q q j = 0 := by
  simpa using lin_sum (y := 0) (hq.total.trans Complex.ofReal_zero.symm) P Q

theorem Edges.lin_sq (hq : Edges i k q) (P Q : ℝ) :
    ∑ j, lin P Q q j ^ 2 = n * ((P*P+Q*Q)/2) := by
  simpa using lin_sq_sum hq.unit (y := 0) (hq.square.trans Complex.ofReal_zero.symm) P Q

theorem Edges.value_zero (hq : Edges i k q) (hk : 0 < k) (hkn : k ≤ n)
    (hs : (n : ℝ)*s = k) (hd : (n : ℝ)*d = arcU n k) (P Q F : ℝ) :
    ∑ j, value i k s P Q F d q j = 0 := by
  unfold value
  simp_rw [mul_add (dirWeight i k s _)]
  rw [sum_add_distrib, sum_add_distrib, dirWeight_sum, ← sum_mul,
    lin_sum (hq.inside_eq hk), hq.lin_zero, dirWeight_zero i hkn hs,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hd]
  ring

omit [NeZero n] in
private theorem shift_sq (g : Fin n → ℝ) (A : Finset (Fin n)) (e : ℝ) :
    ∑ j ∈ A, (g j + e)^2 =
    (∑ j ∈ A, g j ^ 2) + 2 * e * (∑ j ∈ A, g j) + A.card * e^2 := by
  simp_rw [show ∀ j, (g j + e)^2 = g j^2 + 2*e*g j + e^2 from fun j => by ring]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

theorem Edges.value_spread (hq : Edges i k q) (hk : 0 < k) (hkn : k ≤ n)
    (hs : (n : ℝ)*s = k) (hd : (n : ℝ)*d = arcU n k) (P Q F : ℝ) :
    ∑ j, value i k s P Q F d q j ^ 2 =
    spread P Q F (k*(1-s)) ((1-2*s)*arcU₂ n k) (1-2*s) (arcU n k) d := by
  have hsq (j : Fin n) : value i k s P Q F d q j ^ 2 =
      dirWeight i k s j ^ 2 * (lin P Q q j + F)^2 +
        2*(Q*d)*value i k s P Q F d q j - (Q*d)^2 := by
    unfold value
    ring
  simp_rw [hsq]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hq.value_zero hk hkn hs hd, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, dirWeight_sum_sq i k s
      (fun j => (lin P Q q j + F)^2), shift_sq, shift_sq, hq.lin_zero,
    lin_sum (hq.inside_eq hk), hq.lin_sq, lin_sq_sum hq.unit (hq.inside_sq_eq hk),
    card_univ, Fintype.card_fin, arc_card i hkn, ← hs, ← hd]
  unfold spread
  ring

end Erdos1045.Cone.SmallCaps

