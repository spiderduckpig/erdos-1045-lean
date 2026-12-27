module

public import Diameter.SmallClosure
import Diameter.BuildAfterRegularLine

/-!
# Second-order remainder of a closed list of unit directions
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset
open scoped ComplexConjugate

theorem norm_ray_remainder (x : ℝ) : ‖ray x - 1 - (x : ℂ) * Complex.I‖ ≤ x^2/2 := by
  let z := ray x - 1 - (x : ℂ) * Complex.I
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    positivity
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let v := conj z / (‖z‖ : ℂ)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hn]
  have he : v * z = (‖z‖ : ℂ) := by
    have hn' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    unfold v
    rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ hn']
  have hr : (v * z).re = (v * ray x).re - v.re + v.im * x := by
    unfold z
    rw [mul_sub,mul_sub,mul_one,← mul_assoc,Complex.sub_re,Complex.sub_re,
      Complex.mul_I_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,sub_neg_eq_add]
  rw [he,Complex.ofReal_re] at hr
  linarith only [hr,ray_half hv x]

theorem norm_remainder {d : ℕ} (v : Fin d → ℂ) (x : Fin d → ℝ)
    (hv : ∀ l, ‖v l‖ ≤ 1) (hc : (∑ l, v l * ray (x l)) = ∑ l, v l) :
    ‖∑ l, v l * (x l : ℂ)‖ ≤ (∑ l, x l ^ 2)/2 := by
  let r (l : Fin d) := ray (x l) - 1 - (x l : ℂ) * Complex.I
  have hs : (∑ l, v l * r l) = -((∑ l, v l * (x l : ℂ)) * Complex.I) := by
    simp only [r,mul_sub,mul_one,← mul_assoc,sum_sub_distrib,← sum_mul,hc,sub_self,zero_sub]
  have he := congrArg (fun u : ℂ => ‖u‖) hs
  rw [norm_neg,norm_mul,Complex.norm_I,mul_one] at he
  rw [← he,sum_div]
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (norm_ray_remainder _)

end Erdos1045.Sine
