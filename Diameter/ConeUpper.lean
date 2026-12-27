module

public import Diameter.ConeRadius
public import Diameter.ConeShort
public import Diameter.OddBridgePrice

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

theorem lower_sin {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (1 - y ^ 2 / 6) * x ≤ sin x := by
  have hs := (sq_le_sq₀ hx (hx.trans hy)).mpr hy
  linarith only [sin_ge_sub_cube hx, mul_le_mul_of_nonneg_right hs hx]

theorem lower_entropy {r : ℝ} (hr : 0 < r) : r/2 - 0.69315 ≤ phi r := by
  have h := Real.log_le_sub_one_of_pos (show 0 < r/2 by positivity)
  rw [Real.log_div hr.ne' two_ne_zero] at h
  unfold phi
  linarith only [h, Real.log_two_lt_d9]

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ} {r R x : ℝ}

theorem radius_short (hi : Function.Injective z) (hk : k ∈ layers n) (i : Fin n)
    (hr : 1 ≤ r) (hu : V z 1 1 ≤ k * (r/2 - 0.69315))
    (hx : angle n k ≤ x) (hR : 0 ≤ R) (hcost : r ≤ R * (1 - x ^ 2 / 6)) :
    ‖ratio z k i‖ ≤ R := by
  have h : V z 1 1 ≤ k * phi r := hu.trans
    (mul_le_mul_of_nonneg_left (lower_entropy (zero_lt_one.trans_le hr)) (Nat.cast_nonneg _))
  have ht := radius_le hi hk i hr h
  have ha := angle_pos (n := n) (mem_layers.mp hk).1
  have hs := Real.sin_le (angle_pos (n := n) (by decide : 0 < 1)).le
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)) (zero_le_one.trans hr)
  rw [← Perimeter.angle_mul] at he
  apply le_of_mul_le_mul_right _ (sin_angle_pos (mem_layers.mp hk).1 (mem_layers.mp hk).2)
  linarith only [ht, he, mul_le_mul_of_nonneg_right hcost ha.le,
    mul_le_mul_of_nonneg_left (lower_sin ha.le hx) hR]

theorem radius_long (hf : Feasible z) (hk : k ∈ layers n) (i : Fin n)
    (hx : 0.79 ≤ angle n k) : ‖ratio z k i‖ ≤ 1.5 := by
  have hs : 2/3 ≤ sin (angle n k) := by
    have hs' := sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.79)
    linarith only [hs', sin_mono (by norm_num : (0 : ℝ) ≤ 0.79) (angle_le (mem_layers.mp hk).2) hx]
  rw [norm_ratio z hk]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < sin (angle n k))
  linarith only [OddCase.X_mul_sin_le hf (le_refl 1) hk i, hs]

theorem radius_rough (hn : 128 ≤ n) (hf : Feasible z) (hi : Function.Injective z)
    (hu : V z 1 1 ≤ 0.87) (hk : k ∈ layers n) (hk' : 2 ≤ k) (i : Fin n) :
    ‖ratio z k i‖ ≤ 2.26 := by
  by_cases he : k = 2
  · subst k
    exact radius_short hi hk i (r := 2.259) (x := 0.05) (by norm_num) (by push_cast; linarith)
      (by simpa only [Nat.cast_ofNat, show (2:ℝ) * 0.025 = 0.05 by norm_num] using angle_small hn 2)
      (by norm_num) (by norm_num)
  rcases le_total (angle n k) 0.79 with ha|ha
  · have hk₀ : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    exact radius_short hi hk i (r := 2) (by norm_num) (by linarith) ha (by norm_num) (by norm_num)
  · linarith only [radius_long hf hk i ha]

theorem radius_fine (hn : 128 ≤ n) (hf : Feasible z) (hi : Function.Injective z)
    (hu : V z 1 1 ≤ 0.40) (hk : k ∈ layers n) (hk' : 2 ≤ k) (i : Fin n) :
    ‖ratio z k i‖ ≤ 1.8 := by
  have hk₁ : (2:ℝ) ≤ k := by exact_mod_cast hk'
  by_cases he : k ≤ 3
  · have hk₀ : (k : ℝ) ≤ 3 := by exact_mod_cast he
    exact radius_short hi hk i (r := 1.79) (x := 0.075) (by norm_num) (by linarith)
      (by linarith only [hk₀, angle_small hn k]) (by norm_num) (by norm_num)
  rcases le_total (angle n k) 0.79 with ha|ha
  · have hk₀ : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    exact radius_short hi hk i (r := 1.6) (by norm_num) (by linarith) ha (by norm_num) (by norm_num)
  · linarith only [radius_long hf hk i ha]

end Erdos1045.Cone
