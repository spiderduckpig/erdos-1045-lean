module

public import Diameter.GraphSpecial
public import Diameter.ProjectionForce
public import Diameter.FourierCov
import Diameter.BuildAfterFourierBend

/-!
# Radial force on a polygon measured from the regular one
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Finset Spectral OddCase
open scoped Fin.CommRing ComplexConjugate

variable {n : ℕ} [NeZero n]

def variation (z : Fin n → ℂ) : ZMod n → ℂ := fun i => cyclic z i - w i

theorem kernel_eq (i j : Fin n) :
    kernel (ZMod.finEquiv n j - ZMod.finEquiv n i) = -Projection.factor (regular n) i j := by
  have hi : regular n i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_regular]; norm_num)
  rw [kernel,sub_eq_add_neg (ZMod.finEquiv n j) _,w_add,w_neg,Cone.w_finEquiv,Cone.w_finEquiv,
    ← div_eq_mul_inv,div_sub_one hi,div_div_eq_mul_div,Projection.factor,← neg_sub (regular n i),
    div_neg_eq_neg_div]

theorem variation_chord (z : Fin n → ℂ) (i j : Fin n) :
    chord (variation z) (ZMod.finEquiv n j - ZMod.finEquiv n i) (ZMod.finEquiv n i) =
      Projection.ratio z (regular n) i j - 1 := by
  by_cases h : i = j
  · subst j
    simp
  have hs : ZMod.finEquiv n j - ZMod.finEquiv n i ≠ 0 :=
    sub_ne_zero.mpr ((ZMod.finEquiv n).injective.ne (Ne.symm h))
  unfold variation
  rw [chord_sub,chord_w hs,chord,add_sub_cancel,cyclic,cyclic,
    RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,Cone.w_finEquiv,Cone.w_finEquiv,
    Projection.ratio_symm,Projection.ratio,ite_eq_right (Ne.symm h)]

theorem field_eq (z : Fin n → ℂ) (i : Fin n) :
    (field (variation z) (ZMod.finEquiv n i)).re = Projection.linear z (regular n) i := by
  let e := (ZMod.finEquiv n).toEquiv.trans (Equiv.subRight (ZMod.finEquiv n i))
  rw [field,← Equiv.sum_comp e,Complex.re_sum,Projection.linear,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  change (kernel (ZMod.finEquiv n j - ZMod.finEquiv n i) *
      chord (variation z) (ZMod.finEquiv n j - ZMod.finEquiv n i) (ZMod.finEquiv n i)).re = _
  rw [kernel_eq,variation_chord,neg_mul,Complex.neg_re]

theorem variation_first (z : Fin n → ℂ) :
    hat (variation z) 1 = (n : ℂ)⁻¹ * Word.correlation z - 1 := by
  have hw : hat (w : ZMod n → ℂ) 1 = 1 := by
    rw [hat_apply]
    simp only [mul_one,← w_add,neg_add_cancel,w_zero,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one,inv_mul_cancel₀ (NeZero.ne (n : ℂ))]
  unfold variation
  rw [hat_sub,hw]
  exact congrArg (· - 1) (Cone.hat_one z)

theorem field_mean (hn : 1 < n) (z : Fin n → ℂ) :
    (hat (field (variation z)) 0).re = ((n:ℝ)-1) * Cone.deficit z / (n:ℝ)^2 := by
  have hp : (n : ℝ) ≠ 0 := NeZero.ne _
  rw [hat_field_zero _ hn,variation_first,Cone.deficit_eq,← Complex.ofReal_natCast,
    ← Complex.ofReal_one,← Complex.ofReal_inv,← Complex.ofReal_sub,
    Complex.mul_re,Complex.sub_re,Complex.mul_re]
  simp only [Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,sub_zero]
  field_simp
  ring

theorem field_mean_eq (z : Fin n → ℂ) :
    (hat (field (variation z)) 0).re =
      (∑ i, Projection.linear z (regular n) i) / (n:ℝ) := by
  rw [hat_zero,← Equiv.sum_comp (ZMod.finEquiv n).toEquiv,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re,Complex.re_sum,← div_eq_inv_mul]
  exact congrArg (· / (n:ℝ)) (sum_congr rfl fun i _ => field_eq z i)

theorem reHat_mean_norm (f : ZMod n → ℂ) : ‖reHat f 0‖ = |(hat f 0).re| := by
  rw [reHat,hat_zero,hat_zero,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re,Complex.re_sum]

theorem weighted_sum (z : Fin n → ℂ) (a b : Fin n) :
    ∑ i, signs a b i * (field (variation z) i).re =
      ∑ i, Projection.cutSign a b i * Projection.linear z (regular n) i := by
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  refine sum_congr rfl fun i _ => ?_
  change signs a b (ZMod.finEquiv n i) * (field (variation z) (ZMod.finEquiv n i)).re = _
  rw [signs,RingEquiv.symm_apply_apply,field_eq]

end Erdos1045.Radial
