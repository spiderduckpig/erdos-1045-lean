module

public import Diameter.SaturationSineBounds
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real

/-- The point on the unit circle with lifted angle x. -/
def ray (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

/-- The chord of the unit circle from angle a to angle b. -/
def segment (a b : ℝ) : ℂ := ray b - ray a

theorem ray_add (a b : ℝ) : ray (a+b) = ray a * ray b := by
  rw [ray,ray,ray,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem ray_re (a : ℝ) : (ray a).re = cos a := by
  simp [ray,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem ray_im (a : ℝ) : (ray a).im = sin a := by
  simp [ray,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem norm_ray (a : ℝ) : ‖ray a‖ = 1 := by simp [ray]

theorem segment_midpoint (a b : ℝ) :
    segment a b = ((2 * sin ((b-a)/2) : ℝ) : ℂ) * Complex.I * ray ((a+b)/2) := by
  have he (x : ℝ) : ray x - ray (-x) = ((2*sin x : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ray_re,ray_im,-Complex.ofReal_sin]
    ring
  rw [← he,sub_mul,← ray_add,← ray_add,show (b-a)/2 + (a+b)/2 = b by ring,
    show -((b-a)/2)+(a+b)/2 = a by ring,segment]

theorem norm_segment (a b : ℝ) (hab : a ≤ b) (hπ : b-a ≤ 2*π) :
    ‖segment a b‖ = 2 * sin ((b-a)/2) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (b-a)/2 by linarith) (by linarith)
  rw [segment_midpoint,norm_mul,norm_mul,norm_ray,Complex.norm_I,mul_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (mul_nonneg zero_le_two hs)]

theorem dot_segment (a b c d : ℝ) :
    planeDot (segment a b) (segment c d) =
      4 * sin ((b-a)/2) * sin ((d-c)/2) * cos ((c+d)/2 - (a+b)/2) := by
  rw [segment_midpoint,segment_midpoint,cos_sub]
  simp only [planeDot,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,ray_re,ray_im]
  ring

theorem dot_self_segment (a b c d : ℝ) (h : b-a = d-c) :
    planeDot (segment a b) (segment a b) = planeDot (segment c d) (segment c d) := by
  rw [dot_segment,dot_segment,h,sub_self,sub_self]

/-- Compressing the gap between two arcs increases their scalar product. -/
theorem dot_compress {a b c d x y z w : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hs : d-a ≤ π) (hlen : y-x = b-a) (hr : w-z = d-c)
    (ho : y ≤ z) (hg : z-y ≤ c-b) :
    planeDot (segment a b) (segment c d) ≤ planeDot (segment x y) (segment z w) := by
  rw [dot_segment,dot_segment,hlen,hr]
  have ha := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (b-a)/2 by linarith)
    (by linarith [pi_pos])
  have hb := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (d-c)/2 by linarith)
    (by linarith [pi_pos])
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) ha) hb)
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

theorem norm_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, planeDot (f i) (f j) := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum]
  simp only [planeDot,sum_add_distrib,sum_mul,mul_sum]
  congr 1 <;> exact sum_comm

theorem dot_swap (a b : ℂ) : planeDot a b = planeDot b a := by
  unfold planeDot
  ring

/-- The relative contribution to the squared-distance loss when a gap
with half-angle G is inserted between two blocks of half-angles X and Y. -/
def loss (X Y G H S : ℝ) : ℝ :=
  4 * sin X * sin Y * sin G * sin H / sin S ^ 2

theorem loss_pos {X Y G H S : ℝ} (hx : X ∈ Set.Ioo 0 π) (hy : Y ∈ Set.Ioo 0 π)
    (hg : G ∈ Set.Ioo 0 π) (hh : H ∈ Set.Ioo 0 π) (hs : S ∈ Set.Ioo 0 π) :
    0 < loss X Y G H S := by
  unfold loss
  have := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have := sin_pos_of_pos_of_lt_pi hg.1 hg.2
  have := sin_pos_of_pos_of_lt_pi hh.1 hh.2
  have := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  positivity

/-- The change in the two cross terms when the second chord is rotated
by twice G. The midpoint separation before the insertion is H minus G. -/
theorem gap_cross (a b c d G : ℝ) :
    2 * (planeDot (segment a b) (segment c d) -
      planeDot (segment a b) (segment (c+2*G) (d+2*G))) =
    16 * sin ((b-a)/2) * sin ((d-c)/2) * sin G * sin ((c+d)/2 - (a+b)/2 + G) := by
  let H := (c+d)/2 - (a+b)/2 + G
  have he : cos ((c+d)/2 - (a+b)/2) = cos (H-G) := by simp [H]
  have hf : cos ((c+2*G+(d+2*G))/2 - (a+b)/2) = cos (H+G) := by
    unfold H
    congr 1
    ring
  rw [dot_segment,dot_segment,add_sub_add_right_eq_sub,he,hf,cos_sub H G,cos_add H G]
  change _ = _ * sin H
  ring

end Erdos1045.Sine
