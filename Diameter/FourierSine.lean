module

public import Diameter.FourierGrid
public import Diameter.ProjectionDirichlet

/-!
# Error bounds for the integer sine grid

Reduce to the first quadrant. A degree nineteen series at an integer ratio,
a uniform bound on the remainder and a bound on the approximation to π
justify the two outward roundings.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral.Grid

open Real Finset Perimeter

def poly (x : ℝ) : ℝ :=
  x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 - x^11 / 39916800 +
    x^13 / 6227020800 - x^15 / 1307674368000 + x^17 / 355687428096000 -
      x^19 / 121645100408832000

private theorem im_term (x : ℝ) (k : ℕ) :
    (((x : ℂ) * Complex.I)^k / k.factorial).im =
      x^k * (Complex.I ^ (k % 4)).im / (k.factorial : ℝ) := by
  rw [Complex.div_natCast_im, mul_pow, ← Complex.ofReal_pow, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.I_pow_eq_pow_mod]

set_option maxHeartbeats 2000000 in
private theorem im_series (x : ℝ) :
    (∑ k ∈ range 20, ((x : ℂ) * Complex.I)^k / k.factorial).im = poly x := by
  have hI : Complex.I^3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq, neg_one_mul]
  rw [Complex.im_sum]
  simp only [im_term, sum_range_succ, sum_range_zero]
  norm_num [Nat.factorial, Complex.I_sq, hI, poly]
  ring

theorem sin_poly_bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    |sin x - poly x| ≤ 1 / 10^11 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = x := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hg : ‖(x : ℂ) * Complex.I‖ / (Nat.succ 20 : ℝ) ≤ 1 / 2 := by
    rw [hn]
    norm_num
    linarith
  have he := Complex.exp_bound' (n := 20) hg
  rw [hn] at he
  have hi := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, im_series] at hi
  refine hi.trans ?_
  have hh := pow_le_pow_left₀ hx hx' 20
  norm_num [Nat.factorial] at hh ⊢
  linarith

set_option maxHeartbeats 2000000 in
theorem poly_ratio (x d : ℕ) (hd : 0 < d) :
    ((plus x d : ℝ) - (minus x d : ℝ)) / (den d : ℝ) = poly ((x : ℝ) / d) := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold plus minus den poly
  push_cast
  field_simp
  ring

variable {n j : ℕ} [NeZero n]

private theorem arg_eq (n j : ℕ) :
    (pn j : ℝ) / pd n = 3.141592653590 * j / n := by
  unfold pn pd
  push_cast
  ring

private theorem arg_bounds (hj : j ≤ n/2) :
    0 ≤ (pn j : ℝ) / pd n ∧ (pn j : ℝ) / pd n ≤ 2 ∧
    |angle n j - (pn j : ℝ) / pd n| ≤ 1 / 10^11 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hj' : 2 * (j : ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
  have hj₀ : 0 ≤ (j : ℝ) := by positivity
  rw [arg_eq, angle, ← sub_div, abs_div, abs_of_pos hn]
  refine ⟨by positivity, (div_le_iff₀ hn).mpr (by linarith), (div_le_iff₀ hn).mpr ?_⟩
  rw [abs_le]
  constructor <;> nlinarith [pi_gt_d20, pi_lt_d20]

private theorem sin_approx (hj : j ≤ n/2) :
    |sin (angle n j) - poly ((pn j : ℝ) / pd n)| ≤ 1 / (sc : ℝ) := by
  obtain ⟨hp,hp',ha⟩ := arg_bounds hj
  have he := (abs_sin_sub_sin_le _ _).trans ha
  have ht := sin_poly_bound _ hp hp'
  refine (abs_sub_le _ _ _).trans ((add_le_add he ht).trans ?_)
  norm_num [sc]

theorem sc_pos : 0 < (sc : ℝ) := by norm_num [sc]

theorem div_bounds (p q : ℕ) (hq : 0 < q) :
    ((p/q : ℕ) : ℝ) ≤ (p : ℝ) / q ∧ (p : ℝ) / q < ((p/q : ℕ) : ℝ) + 1 := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hq', div_lt_iff₀ hq', mul_comm _ (q : ℝ)]
  constructor
  · rw [mul_comm]
    exact_mod_cast Nat.div_mul_le_self p q
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ p hq

theorem sin_small (hj : j ≤ n/2) :
    (smallSin n j : ℝ) - 1 ≤ sc * sin (angle n j) ∧
      sc * sin (angle n j) ≤ (smallSin n j : ℝ) + 2 := by
  have hd : 0 < pd n := Nat.mul_pos (by decide) (NeZero.pos n)
  have hd' : 0 < den (pd n) := by unfold den; positivity
  have ht := sin_approx hj
  rw [← poly_ratio _ _ hd, le_div_iff₀ sc_pos, ← abs_of_pos sc_pos, ← abs_mul] at ht
  rw [mul_comm, mul_sub, ← mul_div_assoc] at ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  unfold smallSin
  by_cases h : minus (pn j) (pd n) ≤ plus (pn j) (pd n)
  · have hh := div_bounds ((plus (pn j) (pd n) - minus (pn j) (pd n))*sc) _ hd'
    rw [Nat.cast_mul, Nat.cast_sub h, mul_comm _ (sc : ℝ)] at hh
    constructor <;> linarith only [hh.1,hh.2,h₁,h₂]
  · have hneg : (plus (pn j) (pd n) : ℝ) - (minus (pn j) (pd n) : ℝ) ≤ 0 := by
      exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))
    have hzero := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos sc_pos.le hneg)
      (Nat.cast_nonneg (α := ℝ) (den (pd n)))
    have hs : 0 ≤ sin (angle n j) := by
      by_cases hz : j = 0
      · simp [hz, angle]
      exact (sin_angle_pos (by omega) hj).le
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), zero_mul, Nat.zero_div, Nat.cast_zero]
    constructor <;> linarith only [hzero, h₂, mul_nonneg sc_pos.le hs]


theorem fold_le (n j : ℕ) : foldIndex n j ≤ n/2 := by
  unfold foldIndex
  omega

private theorem sign_pow (k : ℕ) : (-1:ℝ)^k = if k%2 = 0 then 1 else -1 := by
  have h : (-1:ℝ)^k = (-1:ℝ)^(k%2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul]
    norm_num
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one k with he|he <;> simp [he]

theorem sin_fold (n j : ℕ) [NeZero n] :
    sin (angle n j) =
      if (j/n)%2 = 0 then sin (angle n (foldIndex n j)) else -sin (angle n (foldIndex n j)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have h₁ : angle n j = angle n (j%n) + (j/n : ℕ) * π := by
    conv_lhs => rw [← Nat.mod_add_div j n]
    rw [angle_add]
    simp only [angle, Nat.cast_mul]
    field_simp
  have h₂ : sin (angle n (foldIndex n j)) = sin (angle n (j%n)) := by
    unfold foldIndex
    rcases le_total (j%n) (n-j%n) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    have he : angle n (n-j%n) = π - angle n (j%n) := by
      rw [angle, angle, Nat.cast_sub (Nat.mod_lt j (NeZero.pos n)).le]
      field_simp
    rw [he, sin_pi_sub]
  rw [h₁, sin_add_nat_mul_pi, sign_pow, h₂]
  split <;> simp

theorem folding (n j : ℕ) [NeZero n] :
    (bot n j : ℝ) ≤ sc * sin (angle n (foldIndex n j)) ∧
      sc * sin (angle n (foldIndex n j)) ≤ (top n j : ℝ) := by
  obtain ⟨hl,hu⟩ := sin_small (fold_le n j)
  refine ⟨?_, by simpa only [top, Nat.cast_add, Nat.cast_ofNat] using hu⟩
  unfold bot
  by_cases h : 1 ≤ smallSin n (foldIndex n j)
  · rwa [Nat.cast_sub h, Nat.cast_one]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
  apply mul_nonneg sc_pos.le
  by_cases hz : foldIndex n j = 0
  · simp [hz, angle]
  exact (sin_angle_pos (by omega) (fold_le n j)).le

theorem sin_small_index (hj : j ≤ n/2) :
    (bot n j : ℝ) ≤ sc * sin (angle n j) ∧ sc * sin (angle n j) ≤ (top n j : ℝ) := by
  have hn := NeZero.pos n
  have h : foldIndex n j = j := by
    rw [foldIndex, Nat.mod_eq_of_lt (by omega : j < n), min_eq_left (by omega)]
  simpa only [h] using folding n j

theorem bot_le_abs (n j : ℕ) [NeZero n] :
    (bot n j : ℝ) ≤ sc * |sin (angle n j)| := by
  rw [sin_fold]
  split
  · exact (folding n j).1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) sc_pos.le)
  · rw [abs_neg]
    exact (folding n j).1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) sc_pos.le)

end Erdos1045.Spectral.Grid
