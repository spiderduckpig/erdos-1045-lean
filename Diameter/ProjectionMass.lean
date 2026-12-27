module

public import Diameter.ProjectionLow

/-!
# Mean of the bridge multiplier

A telescoping difference of cotangents bounds the cosecant square sum.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

def cc (n j : ℕ) : ℝ := cos (angle n j) / sin (angle n j)
def invsq (n j : ℕ) : ℝ := 1 / sin (angle n j)^2
def mult (n j : ℕ) : ℝ := 1.5 + invsq n j

variable {n j k : ℕ} [NeZero n]

theorem cc_nonneg (hj : 0 < j) (hj' : j ≤ n/2) : 0 ≤ cc n j :=
  div_nonneg (cos_nonneg_of_mem_Icc
    ⟨by linarith [angle_pos (n := n) hj, pi_pos], angle_le hj'⟩) (sin_angle_pos hj hj').le

theorem cc_quarter (hn : 1024 ≤ n) : cc n (n/4) ≤ 1.01 := by
  have hn' : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  let x := π / 4 - angle n (n/4)
  have hx : 0 ≤ x := by
    rw [show x = π / 4 - angle n (n/4) by rfl, sub_nonneg, angle, div_le_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left (quarter_high n) pi_pos.le]
  have hx' : x ≤ 0.003 := by
    unfold x angle
    rw [sub_le_comm, le_div_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left (quarter_low n) pi_pos.le, hn', pi_lt_d4]
  have hs := (sin_le hx).trans hx'
  have hc : 0.999 ≤ cos x := by
    linarith only [one_sub_sq_div_two_le_cos (x := x), pow_le_pow_left₀ hx hx' 2]
  have hs₀ := sin_angle_pos (n := n) (by omega : 0 < n/4) (by omega)
  rw [cc, div_le_iff₀ hs₀, show angle n (n/4) = π/4 - x by unfold x; ring,
    sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four]
  have he : cos x + sin x ≤ 1.01 * (cos x - sin x) := by linarith
  linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2)]

theorem invsq_step (hj : 0 < j) (hj' : j+1 ≤ n/2) :
    invsq n (j+1) * sin (angle n 1) ≤ cc n j - cc n (j+1) := by
  have hs := sin_angle_pos (n := n) hj (by omega)
  have ht := sin_angle_pos (n := n) (by omega : 0 < j+1) hj'
  have hv := sin_angle_pos (n := n) (show 0 < 1 by decide) (by omega)
  have hsin : sin (angle n 1) = sin (angle n (j+1)) * cos (angle n j) -
      cos (angle n (j+1)) * sin (angle n j) := by
    rw [← sin_sub, angle_add, add_sub_cancel_left]
  have he : cc n j - cc n (j+1) =
      sin (angle n 1) / (sin (angle n j) * sin (angle n (j+1))) := by
    rw [cc, cc, hsin]
    field_simp
  rw [he, invsq, div_mul_eq_mul_div, one_mul]
  refine div_le_div_of_nonneg_left hv.le (mul_pos hs ht) ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (grid_mono hj hj' (by omega)) ht.le

theorem invsq_sum (hk : 0 < k) {m : ℕ} (hkm : k ≤ m) (hm : m ≤ n/2) :
    (∑ j ∈ Ioc k m, invsq n j) * sin (angle n 1) ≤ cc n k - cc n m := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [sum_Ioc_succ_top hi, add_mul]
    linarith only [ih (by omega), invsq_step (hk.trans_le hi) hm]

theorem tail_invsq (hn : 1024 ≤ n) :
    ∑ j ∈ Ioc (n/4) (n/2), weight n j * invsq n j ≤ 0.322 * n := by
  have hx : 0 < n/4 := by omega
  have hm : 0 < n/2 := by omega
  have h₁ := invsq_sum (n := n) hx (m := n/2) (by omega) le_rfl
  have h₂ := cc_quarter hn
  have h₃ := cc_nonneg (n := n) hm le_rfl
  have h₄ := small_sine hn (show 0 < 1 by decide) (by decide)
  rw [Nat.cast_one, mul_one] at h₄
  refine le_trans (b := ∑ j ∈ Ioc (n/4) (n/2), invsq n j) (sum_le_sum ?_) ?_
  · intro j _
    have hp : 0 ≤ invsq n j := by unfold invsq; positivity
    exact mul_le_of_le_one_left hp (by unfold weight; split <;> norm_num)
  · apply le_of_mul_le_mul_right _ (sin_angle_pos (show 0 < 1 by decide) (by omega : 1 ≤ n/2))
    linarith only [h₁,h₂,h₃,h₄]

theorem tail_mass (hn : 1024 ≤ n) :
    ∑ j ∈ Ioc (n/4) (n/2), weight n j * mult n j ≤ 0.70 * n := by
  have hn' : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [mult, mul_add, sum_add_distrib, ← sum_mul]
  rw [tail_count (by omega : 2 ≤ n) (cutoff_lt (by omega : 4 ≤ n))]
  linarith only [tail_invsq hn, quarter_low n, hn']

theorem tail_sin (hj : j ∈ Ioc (n/4) (n/2)) :
    1/2 ≤ sin (angle n j)^2 := by
  obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
  have hp : (n:ℝ) ≤ 4 * (j:ℝ) := by exact_mod_cast (show n ≤ 4*j by omega)
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ha : π / 4 ≤ angle n j := by
    rw [angle, le_div_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left hp pi_pos.le]
  have he := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (angle_le hj₁) ha
  rw [sin_pi_div_four] at he
  have hq := pow_le_pow_left₀ (by positivity) he 2
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hq
  linarith

theorem mult_bounds (hj : j ∈ Ioc (n/4) (n/2)) : 2.5 ≤ mult n j ∧ mult n j ≤ 3.5 := by
  have ht := tail_sin hj
  have hp : 0 < sin (angle n j)^2 := by linarith
  have hq := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one (angle n j)) 2
  rw [sq_abs] at hq
  unfold mult invsq
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ hp]; linarith
  · rw [← le_sub_iff_add_le', div_le_iff₀ hp]; linarith

theorem mult_anti (hj : j ∈ Ioc (n/4) (n/2)) (hk : k ∈ Ioc (n/4) (n/2))
    (hjk : j ≤ k) : mult n k ≤ mult n j := by
  have hj₀ : 0 < j := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
  have hs := sin_angle_pos hj₀ (mem_Ioc.mp hj).2
  exact add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one (pow_pos hs 2)
    (pow_le_pow_left₀ hs.le (grid_mono hj₀ (mem_Ioc.mp hk).2 hjk) 2))

end Erdos1045.Projection.Bridge
