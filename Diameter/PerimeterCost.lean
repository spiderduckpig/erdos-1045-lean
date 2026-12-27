module

public import Diameter.PerimeterPrefix
public import Diameter.PerimeterSlotDefs

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

open Real Finset OddCase

variable {n j k : ℕ} [NeZero n]

def contribution (n j k : ℕ) : ℝ :=
  sin (angle n j)^2 * (beta n k * sin (angle n (k-j))^2 * price n (k-j))

theorem cost_eq_sum (n r j : ℕ) :
    prefixCost n r (beta n) (price n) j = ∑ k ∈ Ioc j r, contribution n j k := by
  rw [prefixCost, mul_sum]
  rfl

theorem scale_nonneg (x : ℝ) : 0 ≤ scale x := by unfold scale; positivity

theorem mass_nonneg (j : ℕ) (hk : 2 ≤ k) : 0 ≤ mass j k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < (k : ℝ)^2 - 1 := by nlinarith
  unfold mass
  positivity

theorem pi_four_upper : π^4 ≤ 97.42 := by
  have hp : π ≤ 3.1416 := by linarith [pi_lt_d4]
  linarith only [pow_le_pow_left₀ pi_pos.le hp 4]

theorem chord_upper (hj : 0 < j) (hj' : j ≤ n/4) :
    sin (angle n j) ≤ chord (frac n j) := by
  have hx := (frac_pos (n := n) hj).le
  have hx' := frac_le hj'
  have hpos : 0 ≤ 1 - 1.4 * frac n j ^ 2 := by nlinarith
  rw [angle_eq]
  exact (sin_pi_upper hx hx').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [pi_lt_d4] : π ≤ 3.142) hx) hpos)

theorem charge_upper (hj : 0 < j) (hj' : j ≤ n/4) :
    shortCharge n (n/4) (fun _ ↦ 1.5) j ≤ charge (frac n j) := by
  have hs := (sin_angle_pos (n := n) hj (by omega)).le
  have ht := chord_upper hj hj'
  rw [shortCharge, ite_eq_left hj', charge]
  linarith only [ht, pow_le_pow_left₀ hs ht 2]

theorem standardized_price (hj : j < k) (hk' : k ≤ n/4) :
    sin (angle n (k-j))^2 * price n (k-j) ≤
      angle n (k-j)^2 * (0.35 + 4.3*(frac n k - frac n j)) := by
  have he : ((k-j : ℕ) : ℝ) / n = frac n k - frac n j := by
    rw [Nat.cast_sub hj.le]
    unfold frac
    ring
  have hh := priceNum_envelope (n := n) (show 0 < k-j by omega) (by omega)
  rw [he, show (35:ℝ)/100 = 0.35 by norm_num, show (43:ℝ)/10 = 4.3 by norm_num] at hh
  exact hh

theorem early_price_upper (hn : 256 ≤ n) (hj : 0 < j) (hjk : j < k) (hk' : k ≤ n/4) :
    sin (angle n (k-j))^2 * price n (k-j) ≤ angle n (k-j)^2 * earlyPrice j k := by
  unfold earlyPrice
  split
  next hk =>
    rw [show k-j = 1 by omega]
    have ha := angle_pos (n := n) (by decide : 0 < 1)
    exact mul_le_mul (pow_le_pow_left₀ (sin_angle_pos (by decide) (by omega)).le
      (Real.sin_le ha.le) 2) (first_price hn) (price_nonneg _ _) (sq_nonneg _)
  next =>
    refine (standardized_price hjk hk').trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk.le
    have he := div_le_div_of_nonneg_left (sub_nonneg.mpr hjk') (by norm_num : (0:ℝ) < 256) hn'
    unfold frac
    rw [sub_div] at he
    linarith only [he]

theorem rate_mass (n : ℕ) [NeZero n] (hj : 0 < j) (hjk : j < k) :
    (π * frac n j)^2 * beta n k * angle n (k-j)^2 =
      π^4 * mass j k * amplitude (frac n k) := by
  have hn := NeZero.pos n
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hk₀ : (0 : ℝ) < k := by linarith
  have hk₁ : (0 : ℝ) < (k:ℝ)^2 - 1 := by nlinarith
  have he : (1:ℝ) - (1 / (k:ℝ))^2 = ((k:ℝ)^2 - 1) / (k:ℝ)^2 := by field_simp
  unfold beta rate
  rw [he]
  unfold angle mass frac step
  rw [Nat.cast_sub hjk.le]
  field_simp

theorem contribution_upper {B : ℝ} (hj : 0 < j) (hjk : j < k) (hk : k ≤ n/4)
    (hB : 0 ≤ B) (hp : sin (angle n (k-j))^2 * price n (k-j) ≤ angle n (k-j)^2 * B) :
    contribution n j k ≤ scale (frac n j) * (mass j k * amplitude (frac n k) * B) := by
  have h₁ : 2 ≤ k := by omega
  have hj' := hjk.le.trans hk
  have hs := sin_angle_pos (n := n) hj (by omega)
  have ht := sin_pi_upper (frac_nonneg n j) (frac_le hj')
  rw [← angle_eq] at ht
  have hu := pow_le_pow_left₀ hs.le ht 2
  have hb := beta_nonneg h₁ hk
  have ha := amplitude_nonneg (frac_nonneg _ _) (frac_le hk)
  have hm := mass_nonneg j h₁
  have hp₀ := price_nonneg n (k-j)
  calc
    _ = sin (angle n j)^2 * (beta n k * (sin (angle n (k-j))^2 * price n (k-j))) := by
      unfold contribution
      ring
    _ ≤ (angle n j * (1 - 1.4*(frac n j)^2))^2 *
        (beta n k * (angle n (k-j)^2 * B)) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_left hp hb) (by positivity) (sq_nonneg _)
    _ = π^4 * (1 - 1.4*(frac n j)^2)^2 * (mass j k * amplitude (frac n k) * B) := by
      rw [angle_eq n j]
      linear_combination (1 - 1.4*(frac n j)^2)^2 * B * rate_mass n hj hjk
    _ ≤ _ := by
      unfold scale
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi_four_upper
        (sq_nonneg _)) (by positivity)

theorem contribution_early (hn : 256 ≤ n) (hj : 0 < j) (hjk : j < k) (hk : k ≤ n/4) :
    contribution n j k ≤ scale (frac n j) * (mass j k * 0.215 * earlyPrice j k) := by
  have he : 0 ≤ earlyPrice j k := by
    have h : 0 ≤ (k:ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hjk.le)
    unfold earlyPrice
    split <;> positivity
  refine (contribution_upper hj hjk hk he (early_price_upper hn hj hjk hk)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (amplitude_le (frac_nonneg n k) (frac_le hk))
      (mass_nonneg j (by omega))) he) (scale_nonneg _)

theorem contribution_tail (hj : 0 < j) (hjk : j < k) (hk : k ≤ n/4) :
    contribution n j k ≤ scale (frac n j) * (mass j k * majorant (frac n j) (frac n k)) := by
  have hxy := frac_mono n hjk.le
  refine (contribution_upper hj hjk hk (B := 0.35 + 4.3*(frac n k - frac n j))
    (by linarith) (standardized_price hjk hk)).trans ?_
  rw [mul_assoc (mass j k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (amplitude_majorant (frac_nonneg n j) hxy (frac_le hk)) (mass_nonneg j (by omega)))
    (scale_nonneg _)

end Erdos1045.Perimeter.Uniform
