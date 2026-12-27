module

public import Diameter.GraphLag

/-! # The nearly semicircular cut -/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Real Spectral

variable {n : ℕ} [NeZero n] {a b : Fin n}

theorem special_tail (hn : 128 ≤ n) (h : lag a b = 1 / (n : ℝ)) :
    tail (signs a b) ≤ 0.19 := by
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ lag a b := by rw [h]; positivity
  have hu : lag a b ≤ 1/128 := by
    rw [h]
    exact one_div_le_one_div_of_le (by norm_num) hn'
  have hs := tail_quadratic ht (by linarith only [hu]) (signs_tail (by omega) a b)
  linarith only [hs,(sq_le_sq₀ ht (by norm_num)).mpr hu,sq_nonneg (lag a b ^ 2)]

theorem special_even (hn : 128 ≤ n) (h : lag a b = 1 / (n : ℝ)) {j : ℕ}
    (hj : j = 2 ∨ j = 4) : mass (signs a b) j ≤ 0.00049 := by
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs := sine_pos (by omega : 0 < j) (by omega : j < n)
  have he : sin (π * j * (1/2 - 1 / (n : ℝ)))^2 = (sine n j)^2 := by
    rw [sine]
    rcases hj with rfl | rfl
    · rw [Nat.cast_ofNat, show π * 2 * (1/2 - 1 / (n : ℝ)) = π-π*2/n by ring,sin_pi_sub]
    · rw [Nat.cast_ofNat, show π * 4 * (1/2 - 1 / (n : ℝ)) = 2*π-π*4/n by ring,
        sin_two_pi_sub,neg_sq]
  rw [signs_mass a b (by omega) (by omega),lag_angle,h,he]
  calc
    _ = 8 / (n : ℝ)^2 := by field_simp
    _ ≤ 0.00049 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hn'])

theorem special_odd (hn : 128 ≤ n) (h : lag a b = 1 / (n : ℝ)) {j : ℕ}
    (hj : j = 3 ∨ j = 5) :
    mass (signs a b) j = 8 * cos (π*j/n)^2 / ((n : ℝ) * sin (π*j/n))^2 := by
  rw [signs_mass a b (by omega) (by omega),lag_angle,h,sine]
  rcases hj with rfl | rfl
  · rw [Nat.cast_ofNat,show π * 3 * (1/2 - 1 / (n : ℝ)) = (π/2-π*3/n) + π by ring,
      sin_add_pi,sin_pi_div_two_sub,neg_sq]
  · rw [Nat.cast_ofNat,show π * 5 * (1/2 - 1 / (n : ℝ)) = (π/2-π*5/n) + π + π by ring,
      sin_add_pi,sin_add_pi,sin_pi_div_two_sub,neg_neg]

theorem special_upper (hn : 128 ≤ n) (h : lag a b = 1 / (n : ℝ)) :
    mass (signs a b) 3 ≤ 0.0905 := by
  let x := π * 3 / (n : ℝ)
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < π/2 := by
    unfold x
    rw [div_lt_iff₀ hn₀]
    nlinarith only [hn',pi_pos]
  have hcos := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hx'⟩
  have he := lt_tan hx hx'
  rw [tan_eq_sin_div_cos,lt_div_iff₀ hcos] at he
  have hsin := (mul_pos hx hcos).trans he
  have hv : π * 3 * cos x ≤ n * sin x := by
    rw [show π*3 = n*x by unfold x; field_simp,mul_assoc]
    exact mul_le_mul_of_nonneg_left he.le hn₀.le
  rw [special_odd hn h (.inl rfl),Nat.cast_ofNat]
  change 8 * cos x ^ 2 / ((n : ℝ)*sin x)^2 ≤ _
  rw [div_le_iff₀ (by positivity)]
  have hv' := (sq_le_sq₀ (by positivity) (by positivity)).mpr hv
  linarith only [hv',mul_le_mul_of_nonneg_right pi_window.1 (sq_nonneg (cos x)),sq_nonneg (cos x)]

theorem special_lower (hn : 128 ≤ n) (h : lag a b = 1 / (n : ℝ)) {j : ℕ}
    (hj : j = 3 ∨ j = 5) :
    8 * (1 - (3.142 * j / 128 : ℝ)^2/2)^2 / (9.87 * j^2 : ℝ) ≤ mass (signs a b) j := by
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hx : π * j / n ≤ 3.142 * (j : ℝ) / 128 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith [pi_lt_d4]) hj₀.le)
      (by norm_num) hn'
  have hp : 0 ≤ 1 - (3.142 * j / 128 : ℝ)^2/2 := by
    rcases hj with rfl | rfl <;> norm_num
  have hc : 1 - (3.142 * j / 128 : ℝ)^2/2 ≤ cos (π*j/n) :=
    le_trans (by linarith only [(sq_le_sq₀ (by positivity) (by positivity)).mpr hx])
      one_sub_sq_div_two_le_cos
  have hs : 0 < sin (π*j/n) := sine_pos (by omega) (by omega)
  have he : n * sin (π*j/n) ≤ π * j := by
    refine (mul_le_mul_of_nonneg_left (sin_le (by positivity)) (by positivity :
      (0 : ℝ) ≤ n)).trans_eq ?_
    field_simp
  rw [special_odd hn h hj]
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hp (hp.trans hc)).mpr hc)
    (by norm_num)) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right pi_window.2 (sq_nonneg _)

theorem signs_special (hn : 128 ≤ n) (hab : 2*((b-a).val+2) = n) :
    Lx (signs a b) ≤ 0.081 ∧ Ly (signs a b) ≤ 0.15 := by
  have hh : 2 * (((b-a).val : ℝ)+2) = n := by exact_mod_cast hab
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h : lag a b = 1 / (n : ℝ) := by
    rw [lag]
    field_simp
    linarith
  have h3 : 0.089 ≤ mass (signs a b) 3 :=
    le_trans (by norm_num) (special_lower hn h (.inl rfl))
  have h5 : 0.031 ≤ mass (signs a b) 5 :=
    le_trans (by norm_num) (special_lower hn h (.inr rfl))
  have ht := special_tail hn h
  constructor
  · linarith only [Lx_refined hn (abs_signs a b),ht,special_upper hn h,
      special_even hn h (.inl rfl),special_even hn h (.inr rfl)]
  · linarith only [Ly_refined hn (abs_signs a b),ht,h3,h5]

end Erdos1045.Radial
