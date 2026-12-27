module

public import Diameter.SmallThree

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set Finset

def E (v : ℂ) (b : ℝ) :=
  min (1/2) (-v.re/2 + |v.im| *b/6 + max v.re 0 * b^2/24)

theorem ray_eval (v : ℂ) (x : ℝ) : (v * ray x).re = v.re * cos x - v.im * sin x := by
  rw [Complex.mul_re,ray_re,ray_im]

theorem ray_Law (v : ℂ) :
    Law univ (fun x => (v * ray x).re) (fun x => -(v * ray x).im)
      (fun x => -(v * ray x).re) := by
  simp only [Complex.mul_re,Complex.mul_im,ray_re,ray_im]
  refine ⟨convex_univ,fun x _ => ?_,fun x _ => ?_⟩
  · exact (((hasDerivAt_cos x).const_mul v.re).sub
      ((hasDerivAt_sin x).const_mul v.im)).congr_deriv (by ring)
  · exact (((hasDerivAt_sin x).const_mul v.re).add
      ((hasDerivAt_cos x).const_mul v.im)).neg.congr_deriv (by ring)

theorem cos_error (x : ℝ) : cos x - 1 + x^2/2 ≤ x^4/24 := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => 1-u^2/2+u^4/24-cos u)
      (sin t - (t - t^3/6)) t := by
    have h := hasDerivAt_id' t
    exact (((((h.pow 2).div_const 2).const_sub 1).add
      ((h.pow 4).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv (by ring)
  obtain ⟨t,ht,he⟩ := Perimeter.mean_value (abs_nonneg x) (fun t _ => hd t)
  rw [cos_abs,cos_zero,sq_abs,show |x|^4=x^4 by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]] at he
  have hn := mul_nonneg (sub_nonneg.mpr (sin_ge_sub_cube ht.1)) (sub_nonneg.mpr (abs_nonneg x))
  linarith

theorem ray_half {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) :
    (v * ray x).re ≤ v.re - v.im*x + 1/2*x^2 := by
  have h := (ray_Law v).upper (mem_univ 0) (mem_univ x) (1/2) fun t _ => by
    have h₀ := Complex.abs_re_le_norm (v * ray (0+(x-0)*t))
    rw [norm_mul,hv,norm_ray] at h₀
    linarith [(abs_le.mp h₀).1]
  have hr : ray 0 = 1 := by simp [ray]
  rw [rem,hr,mul_one,sub_zero] at h
  linarith

theorem ray_bound {v : ℂ} {x b : ℝ} (hv : ‖v‖ = 1) (hx : |x| ≤ b) :
    (v * ray x).re ≤ v.re - v.im*x + E v b*x^2 := by
  unfold E
  rcases le_total (1/2) (-v.re/2 + |v.im| *b/6 + max v.re 0 * b^2/24) with h|h
  · rw [min_eq_left h]
    exact ray_half hv x
  rw [min_eq_right h,ray_eval]
  have hc : 0 ≤ cos x - 1 + x^2/2 := by linarith [one_sub_sq_div_two_le_cos (x := x)]
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left v.re 0) hc
  have h₂ := mul_le_mul_of_nonneg_left (cos_error x) (le_max_right v.re 0)
  have hsq := (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans hx)).mpr hx
  rw [sq_abs] at hsq
  have h₃ := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (le_max_right v.re 0) (sq_nonneg x))
  have h₄ : v.im * (x - sin x) ≤ |v.im| * (b*x^2/6) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub_sin_le x).trans ?_) (abs_nonneg _)
    rw [pow_succ,sq_abs]
    linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  linarith

theorem closure_bound {ι : Type*} (s : Finset ι) (v : ι → ℂ) (y b : ι → ℝ)
    (hv : ∀ i ∈ s, ‖v i‖ = 1) (hy : ∀ i ∈ s, |y i| ≤ b i)
    (hc : (∑ i ∈ s, v i * ray (y i)) = 0) :
    0 ≤ ∑ i ∈ s, ((v i).re - (v i).im * y i + E (v i) (b i) * y i^2) := by
  have h := sum_le_sum fun i hi => ray_bound (hv i hi) (hy i hi)
  rwa [← Complex.re_sum,hc,Complex.zero_re] at h

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

def v (d : Chart z) (t : ℕ → ℝ) (θ : ℝ) (i : ℕ) :=
  (-1:ℂ)^i * ray (t (d.J i) + θ)

theorem norm_v (d : Chart z) (t : ℕ → ℝ) (θ : ℝ) (i : ℕ) : ‖d.v t θ i‖ = 1 := by
  simp [v,norm_ray]

theorem pivot (d : Chart z) (t : ℕ → ℝ) (θ p : ℝ) :
    (∑ i ∈ range d.h, d.v t θ i * ray (d.t (d.J i) - t (d.J i) - p)) = 0 := by
  have he (i : ℕ) : d.v t θ i * ray (d.t (d.J i) - t (d.J i) - p) =
      (-1:ℂ)^i * d.u (d.J i) * ray (θ - p) := by
    rw [v,mul_assoc,← ray_add,show t (d.J i) + θ + (d.t (d.J i) - t (d.J i) - p) =
      d.t (d.J i) + (θ-p) by ring,ray_add,← mul_assoc]
    rfl
  simp_rw [he]
  rw [← sum_mul,d.closure,zero_mul]

theorem pivot_bound (d : Chart z) (t : ℕ → ℝ) (θ p : ℝ) (b : ℕ → ℝ)
    (hb : ∀ i ∈ range d.h, |d.t (d.J i) - t (d.J i) - p| ≤ b i) :
    let y (i : ℕ) := d.t (d.J i) - t (d.J i) - p
    0 ≤ ∑ i ∈ range d.h,
      ((d.v t θ i).re - (d.v t θ i).im * y i + E (d.v t θ i) (b i) * y i^2) :=
  closure_bound _ _ _ _ (fun i _ => d.norm_v t θ i) hb (d.pivot t θ p)

end Chart

end Erdos1045.Sine
