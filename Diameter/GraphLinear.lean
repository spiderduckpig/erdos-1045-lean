module

public import Diameter.SmallFrame
import Diameter.BuildAfterAlgebraPlacement

/-!
# Bounding a linear functional that vanishes on the closure tangent space
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset

theorem det_norm_le (u v : ℂ) : |planeDet u v| ≤ ‖u‖ * ‖v‖ := by
  rw [planeDet_eq_im]
  exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul,Complex.norm_conj])

theorem det_expansion (u v s : ℂ) :
    s * (planeDet u v : ℂ) - u * (planeDet s v : ℂ) - v * (planeDet u s : ℂ) = 0 := by
  apply Complex.ext <;>
    simp only [planeDet,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im] <;> ring

theorem linear_identity {d : ℕ} (v : Fin d → ℂ) (g x : Fin d → ℝ) (i j : Fin d)
    (hg : ∀ y : Fin d → ℝ, (∑ l, v l * (y l : ℂ)) = 0 → dot g y = 0) :
    dot g x * planeDet (v i) (v j) =
      g i * planeDet (∑ l, v l * (x l : ℂ)) (v j) +
      g j * planeDet (v i) (∑ l, v l * (x l : ℂ)) := by
  let s := ∑ l, v l * (x l : ℂ)
  let D := planeDet (v i) (v j)
  let a := planeDet s (v j)
  let b := planeDet (v i) s
  let y (l : Fin d) := x l * D - (if l = i then a else 0) - (if l = j then b else 0)
  have hy : (∑ l, v l * (y l : ℂ)) = 0 := by
    simp only [y,Complex.ofReal_sub,Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_zero,mul_sub,mul_ite,mul_zero,← mul_assoc,sum_sub_distrib,
      sum_ite_eq',mem_univ,ite_true,← sum_mul]
    exact det_expansion _ _ _
  have hh := hg y hy
  simp only [dot,y,mul_sub,mul_ite,mul_zero,← mul_assoc,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true,← sum_mul] at hh
  change dot g x * D = g i * a + g j * b
  unfold dot
  linarith only [hh]

theorem linear_abs_bound {d : ℕ} (v : Fin d → ℂ) (g x : Fin d → ℝ) (i j : Fin d)
    {a b : ℝ} (hb : 0 < b) (hd : b ≤ |planeDet (v i) (v j)|)
    (hi : |g i| ≤ a) (hj : |g j| ≤ a) (hvi : ‖v i‖ = 1) (hvj : ‖v j‖ = 1)
    (hg : ∀ y : Fin d → ℝ, (∑ l, v l * (y l : ℂ)) = 0 → dot g y = 0) :
    |dot g x| ≤ 2*a/b * ‖∑ l, v l * (x l : ℂ)‖ := by
  let s := ∑ l, v l * (x l : ℂ)
  have ha := (abs_nonneg _).trans hi
  have hx : |planeDet s (v j)| ≤ ‖s‖ := by
    simpa only [hvj,mul_one] using det_norm_le s (v j)
  have hy : |planeDet (v i) s| ≤ ‖s‖ := by
    simpa only [hvi,one_mul] using det_norm_le (v i) s
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  calc
    _ ≤ |dot g x| * |planeDet (v i) (v j)| :=
      mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = |g i * planeDet s (v j) + g j * planeDet (v i) s| := by
      rw [← abs_mul,linear_identity v g x i j hg]
    _ ≤ |g i| * |planeDet s (v j)| + |g j| * |planeDet (v i) s| := by
      simpa only [abs_mul] using abs_add_le (g i * planeDet s (v j)) (g j * planeDet (v i) s)
    _ ≤ a * ‖s‖ + a * ‖s‖ :=
      add_le_add (mul_le_mul hi hx (abs_nonneg _) ha) (mul_le_mul hj hy (abs_nonneg _) ha)
    _ = 2 * a * ‖s‖ := by ring

theorem linear_bound {d : ℕ} (v : Fin d → ℂ) (g x : Fin d → ℝ) (i j : Fin d)
    {a b : ℝ} (hb : 0 < b) (hd : b ≤ |planeDet (v i) (v j)|)
    (hi : |g i| ≤ a) (hj : |g j| ≤ a) (hvi : ‖v i‖ = 1) (hvj : ‖v j‖ = 1)
    (hg : ∀ y : Fin d → ℝ, (∑ l, v l * (y l : ℂ)) = 0 → dot g y = 0) :
    dot g x ≤ 2*a/b * ‖∑ l, v l * (x l : ℂ)‖ :=
  (le_abs_self _).trans (linear_abs_bound v g x i j hb hd hi hj hvi hvj hg)

end Erdos1045.Sine
