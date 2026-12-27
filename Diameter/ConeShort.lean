module

public import Diameter.ConeTransfer
public import Diameter.PerimeterKernel

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

/-- One price covers every child in a balanced split through layer twelve. -/
theorem short_price {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.15) :
    Simple x (sin x * 0.7) := by
  have hs := Real.sin_le (by norm_num : (0 : ℝ) ≤ 0.15)
  have hc := Real.one_sub_sq_div_two_le_cos (x := 0.15)
  apply simple_of_upper hx hx' (by linarith [pi_gt_three]) (by norm_num) (by linarith)
  have hs' : 0 < sin (0.15 : ℝ) :=
    sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  have h : (2 : ℝ)^3 ≤ 1 + cos 0.15 / (sin 0.15 * 0.7) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have he := Real.log_le_log (by norm_num) h
  rw [Real.log_pow, Nat.cast_ofNat] at he
  linarith only [he, Real.log_two_gt_d9, pi_lt_d2]

variable {n j k l : ℕ} [NeZero n] {z : Fin n → ℂ}

omit [NeZero n] in
theorem angle_small (hn : 128 ≤ n) (k : ℕ) : angle n k ≤ (k : ℝ) * 0.025 := by
  rw [Perimeter.angle_mul]
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [angle, Nat.cast_one, mul_one, div_le_iff₀ (show 0 < (n : ℝ) by linarith)]
  linarith only [hn', pi_lt_d2]

private theorem scaled_sin (hn : 128 ≤ n) (hk : 0 < k) (hk' : k ≤ 12) :
    angle n 1 * k ≤ 1.02 * sin (angle n k) := by
  have hk₀ : (k : ℝ) ≤ 12 := by exact_mod_cast hk'
  have hx : angle n k ≤ 0.30 := by linarith only [hk₀, angle_small hn k]
  have h₀ := angle_pos (n := n) hk
  have h := (sq_le_sq₀ h₀.le (by norm_num)).mpr hx
  rw [mul_comm, ← Perimeter.angle_mul]
  nlinarith only [h₀, sin_ge_sub_cube h₀.le, mul_le_mul_of_nonneg_left h h₀.le]

private theorem price_six (hn : 128 ≤ n) (hj : 0 < j) (hj' : j ≤ 6) :
    Simple (angle n j) (sin (angle n j) * 0.7) := by
  have hj₀ : (j : ℝ) ≤ 6 := by exact_mod_cast hj'
  exact short_price (angle_pos hj) (by linarith only [hj₀, angle_small hn j])

/-- Positive part of the excess over the angular cost of edges. -/
def excess (z : Fin n → ℂ) (k : ℕ) : ℝ := max 0 (angular z k - angular z 1)

theorem excess_nonneg (z : Fin n → ℂ) (k : ℕ) : 0 ≤ excess z k := le_max_left _ _

@[simp] theorem excess_one (z : Fin n → ℂ) : excess z 1 = 0 := by simp [excess]

private theorem child (hn : 128 ≤ n) (hi : Function.Injective z)
    (hj : 0 < j) (hj' : j ≤ 6) (hl : 0 < l) (hl' : l ≤ 6) :
    sin (angle n j) * (cos (angle n l) * (Y z 1 j - Y z 1 1) +
      sin (angle n l) * 0.7 * V z 1 j) ≤
    angle n 1 * j * (excess z j + 0.0175 * l * V z 1 j) := by
  have h₁ : j ∈ layers n := mem_layers.mpr ⟨hj, by omega⟩
  have h₂ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have he : Y z 1 j - Y z 1 1 ≤ excess z j := by
    rw [excess, angular_eq z h₁, angular_eq z h₂, add_sub_add_right_eq_sub]
    exact le_max_right _ _
  have hs : sin (angle n j) ≤ angle n 1 * j := by
    rw [mul_comm (angle n 1), ← Perimeter.angle_mul]
    exact Real.sin_le (angle_pos hj).le
  have hc : 0 ≤ cos (angle n l) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [angle_pos (n := n) hl, pi_pos], angle_le (by omega)⟩
  have hv := V_nonneg hi one_pos hj (by omega)
  have hx := excess_nonneg z j
  have hp : sin (angle n l) * 0.7 ≤ 0.0175 * l := by
    linarith only [Real.sin_le (angle_pos (n := n) hl).le, angle_small hn l]
  have ha : cos (angle n l) * (Y z 1 j - Y z 1 1) ≤ excess z j :=
    (mul_le_mul_of_nonneg_left he hc).trans (mul_le_of_le_one_left hx (cos_le_one _))
  exact (mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_mul_of_nonneg_right hp hv))
    (sin_angle_pos hj (by omega)).le).trans (mul_le_mul_of_nonneg_right hs (by positivity))

/-- Balanced splitting with uniform rational majorants for both children. -/
theorem excess_split (hn : 128 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z)
    (hj : 0 < j) (hj' : j ≤ 6) (hl : 0 < l) (hl' : l ≤ 6) :
    ((j + l : ℕ) : ℝ) * excess z (j+l) ≤
      1.02 * ((j : ℝ) * (excess z j + 0.0175 * l * V z 1 j) +
        (l : ℝ) * (excess z l + 0.0175 * j * V z 1 l)) := by
  have ha : 0 < angle n 1 := angle_pos (by omega)
  have hk : j+l ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have h₁ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hs := scaled_sin (k := j+l) hn (by omega) (by omega)
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hs (excess_nonneg _ _)).trans ?_
  have hjv := V_nonneg hi one_pos hj (by omega)
  have hlv := V_nonneg hi one_pos hl (by omega)
  have hjx := excess_nonneg z j
  have hlx := excess_nonneg z l
  have hc := cone_split ho hi one_pos hj hl (by omega)
    (price_six hn hj hj') (price_six hn hl hl')
  have hadd : sin (angle n (j+l)) =
      sin (angle n j) * cos (angle n l) + cos (angle n j) * sin (angle n l) := by
    rw [angle_add, sin_add]
  rw [excess, angular_eq z hk, angular_eq z h₁, add_sub_add_right_eq_sub]
  rcases max_choice (0 : ℝ) (Y z 1 (j+l) - Y z 1 1) with h|h
  · rw [h, mul_zero]
    positivity
  · rw [h]
    linarith only [hc, child hn hi hj hj' hl hl', child hn hi hl hl' hj hj',
      congrArg (· * Y z 1 1) hadd]

end Erdos1045.Cone
