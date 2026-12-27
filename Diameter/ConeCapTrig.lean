module

public import Diameter.ConeCap
public import Diameter.ConeUpper
import Diameter.BuildAfterGraphPrices

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Caps

open Finset Real Perimeter

def wLo (r : ℝ) := max 0.636 (1 - (3.142 * r) ^ 2 / 6)

def wLo₂ (r : ℝ) := max 0 (1 - (6.284 * r) ^ 2 / 6)

def sinLo (b : ℝ) := b - b^3 / 6

def cosLo (b : ℝ) := 2 * (1 - height b)^2 - 1

variable {n k : ℕ} [NeZero n] {b r t R C y : ℝ}

theorem sinLo_nonneg (hb : 0 ≤ b) (hb' : b ≤ 1) : 0 ≤ sinLo b := by
  unfold sinLo
  nlinarith only [hb, mul_le_mul_of_nonneg_right ((sq_le_sq₀ hb zero_le_one).mpr hb') hb]

theorem cosLo_le (hb : 0 ≤ b) (hb' : b ≤ 1) : cosLo b ≤ cos (2*b) := by
  have ht := height_bound (show |b| ≤ b by rw [abs_of_nonneg hb]) hb'
  have h₀ : 0 ≤ 1 - height b := by
    unfold height
    nlinarith only [(sq_le_sq₀ hb zero_le_one).mpr hb', pow_nonneg hb 4]
  rw [cosLo, Real.cos_two_mul]
  linarith only [pow_le_pow_left₀ h₀ (show 1 - height b ≤ cos b by linarith) 2]

theorem sin_shift {s : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) (hb : 0 ≤ b) :
    sin (π * s - b) ≤ 3.142 * r - sinLo b := by
  have h := (le_abs_self _).trans (abs_sin_sub_sin_le (π*s-b) (-b))
  rw [sub_neg_eq_add, sub_add_cancel, abs_of_nonneg (mul_nonneg pi_pos.le hs), sin_neg] at h
  unfold sinLo
  linarith only [h, sin_ge_sub_cube hb, mul_le_mul_of_nonneg_right pi_lt_d4.le hs, hr, hs]

private theorem scale_angle (n k : ℕ) (t : ℝ) :
    t * angle n k = k * (t * angle n 1) := by
  rw [angle_mul]
  ring

private theorem capW_lower (hn : 128 ≤ n) (hk : k ∈ layers n) (ht : 0 < t) (ht' : t ≤ 2) (hR : 0 ≤ R)
    (hr : R * (t * angle n k) ≤ sin (t * angle n k)) : R ≤ capW n k t := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (mem_layers.mp hk).1
  have ha₁ : 0 < angle n 1 := angle_pos (by omega)
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hp : 0 < sin (t * angle n 1) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [angle, Nat.cast_one, mul_one, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith only [mul_lt_mul_of_pos_right (ht'.trans_lt hn') pi_pos]
  rw [capW, le_div_iff₀ (by positivity)]
  rw [scale_angle n k t] at hr ⊢
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sin_le (mul_pos ht ha₁).le) hk₀.le) hR).trans hr

private theorem capW_upper (hn : 128 ≤ n) (hk : k ∈ layers n) (ht : 0 < t)
    (h₀ : t * 0.025 ≤ y) (hc : 0 ≤ C) (hc' : 1 ≤ C * (1 - y^2 / 6)) :
    capW n k t ≤ C := by
  have hs : angle n 1 ≤ 0.025 := by simpa using angle_small hn 1
  have ht₁ := mul_pos ht (angle_pos (n := n) (by decide : 0 < 1))
  have ha := lower_sin ht₁.le ((mul_le_mul_of_nonneg_left hs ht.le).trans h₀)
  have hb : t * angle n 1 ≤ C * sin (t * angle n 1) := by
    linarith only [mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_right hc' ht₁.le]
  have hsin : 0 < sin (t * angle n 1) := by
    by_contra! h
    linarith only [hb, ht₁, mul_nonpos_of_nonneg_of_nonpos hc h]
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (mem_layers.mp hk).1
  rw [capW, div_le_iff₀ (by positivity), scale_angle]
  exact (sin_le (mul_pos hk₀ ht₁).le).trans (by linarith only [mul_le_mul_of_nonneg_left hb hk₀.le])

theorem capW_bounds (hn : 128 ≤ n) (hk : k ∈ layers n) (hr : (k : ℝ) / n ≤ r) :
    wLo r ≤ capW n k 1 ∧ capW n k 1 ≤ 1.0002 ∧
    wLo₂ r ≤ capW n k 2 ∧ capW n k 2 ≤ 1.0005 := by
  have hs : 0 ≤ (k : ℝ) / n := by positivity
  have ha : angle n k ≤ 3.142 * r := by
    rw [angle, mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_right pi_lt_d4.le hs, hr, hs]
  have ha' := angle_le (mem_layers.mp hk).2
  have hpos := angle_pos (n := n) (mem_layers.mp hk).1
  refine ⟨?_, capW_upper hn hk one_pos (y := 0.025) (by norm_num) (by norm_num) (by norm_num),
    ?_, capW_upper hn hk two_pos (y := 0.05) (by norm_num) (by norm_num) (by norm_num)⟩
  · have hp : 0.636 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d4])
    apply capW_lower hn hk one_pos (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 0.636).trans (le_max_left _ _))
    rw [one_mul, max_mul_of_nonneg _ _ hpos.le]
    exact max_le ((mul_le_mul_of_nonneg_right hp hpos.le).trans (mul_le_sin hpos.le ha'))
      (lower_sin hpos.le ha)
  · apply capW_lower hn hk two_pos (by norm_num) (le_max_left _ _)
    have hpos' : 0 < 2 * angle n k := by positivity
    rw [max_mul_of_nonneg _ _ hpos'.le, zero_mul]
    exact max_le (sin_nonneg_of_mem_Icc ⟨hpos'.le, by linarith⟩)
      (lower_sin hpos'.le (by linarith only [ha]))

end Erdos1045.Cone.Caps
