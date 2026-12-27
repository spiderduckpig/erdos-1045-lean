module

public import Diameter.ConvexDirectionFrame

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter
open scoped Fin.NatCast

variable {n k : ℕ} {q : Fin n → ℂ} {b Y : ℝ}

theorem norm_turn (b : ℝ) : ‖turn b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [turn, Complex.sq_norm, Complex.normSq_apply]
  linarith only [sin_sq_add_cos_sq b]

def component (b : ℝ) (q : Fin n → ℂ) (j : Fin n) := (turn b * q j).im

theorem sum_component {A : Finset (Fin n)} (h : ∑ j ∈ A, q j = (Y : ℂ)) (b : ℝ) :
    ∑ j ∈ A, component b q j = -sin b * Y := by
  unfold component
  rw [← Complex.im_sum, ← mul_sum, h]
  simp [turn]

theorem sum_component_sq {A : Finset (Fin n)} (h : ∑ j ∈ A, q j ^ 2 = (Y : ℂ))
    (hu : ∀ j, ‖q j‖ = 1) (b : ℝ) :
    ∑ j ∈ A, component b q j ^ 2 = (A.card : ℝ)/2 - cos (2*b)*Y/2 := by
  have ht (j : Fin n) : component b q j ^ 2 =
      1/2 - (turn b ^ 2 * q j ^ 2).re / 2 := by
    have hn : ‖turn b * q j‖^2 = 1 := by rw [norm_mul, norm_turn, hu, one_mul, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hn
    rw [component, ← mul_pow, pow_two (turn b * q j), Complex.mul_re]
    linarith only [hn]
  simp_rw [ht]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← Complex.re_sum, ← mul_sum,
    h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hcos : (turn b ^ 2).re = cos (2*b) := by
    rw [pow_two, Complex.mul_re, turn, cos_two_mul]
    dsimp
    linarith only [sin_sq_add_cos_sq b]
  rw [hcos]
  ring

variable [NeZero n] {i : Fin n}

theorem ArcFrame.component_lower (hq : ArcFrame i k q) (b : ℝ) (j : Fin n) :
    -1 ≤ component b q j := by
  have h := Complex.abs_im_le_norm (turn b * q j)
  rw [norm_mul, norm_turn, hq.unit, one_mul] at h
  exact (abs_le.mp h).1

theorem ArcFrame.component_upper (hq : ArcFrame i k q) (hk : k ∈ layers n)
    (hb : 0 < b) (hbπ : b < π/2) {j : Fin n} (hj : j ∈ arc i k) :
    component b q j ≤ sin (angle n k - b) := by
  obtain ⟨t,ht,hr,hi⟩ := hq.range j hj
  have hπ := angle_le (mem_layers.mp hk).2
  have ht₁ := abs_le.mp ht
  have h₁ : sin t ≤ sin (angle n k) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht₁.1,hπ]) hπ ht₁.2
  have h₂ : cos (angle n k) ≤ cos t := by
    rw [← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hπ,pi_pos]) ht
  have hb₁ : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith only [hbπ,pi_pos])
  have hb₂ : 0 ≤ cos b :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [hb,pi_pos]) hbπ.le
  simp only [component, Complex.mul_im, turn, hr, hi, sin_sub]
  linarith only [mul_le_mul_of_nonneg_left h₁ hb₂, mul_le_mul_of_nonneg_left h₂ hb₁]

theorem ArcFrame.total_im (hq : ArcFrame i k q) (b : ℝ) : ∑ j, component b q j = 0 := by
  simpa using sum_component (Y := 0) (hq.total.trans Complex.ofReal_zero.symm) b

theorem ArcFrame.inner_im (hq : ArcFrame i k q) (b : ℝ) :
    ∑ j ∈ arc i k, component b q j = -sin b * (k * capW n k 1) :=
  sum_component hq.inside b

theorem ArcFrame.total_im_sq (hq : ArcFrame i k q) (b : ℝ) :
    ∑ j, component b q j ^ 2 = (n : ℝ)/2 := by
  simpa using sum_component_sq (Y := 0) (hq.square.trans Complex.ofReal_zero.symm) hq.unit b

theorem ArcFrame.inner_im_sq (hq : ArcFrame i k q) (hk : k ≤ n) (b : ℝ) :
    ∑ j ∈ arc i k, component b q j ^ 2 =
      (k : ℝ)/2 - cos (2*b)*(k * capW n k 2)/2 := by
  rw [sum_component_sq hq.squareInside hq.unit b, arc_card i hk]

end Erdos1045.Cone

