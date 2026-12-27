module

public import Diameter.GraphCosts

/-!
# Cut prices from the first five harmonics

Parseval accounts for the whole tail. Only the first five modes require
individual estimates, including two small even modes of a nearly half cut.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Finset Spectral Real

variable {n : ℕ} [NeZero n] {η : ZMod n → ℝ}

def spike (j l : ℕ) : ℝ := if l = j then 1 else 0

def pair (n j l : ℕ) : ℝ := spike j l + spike (n-j) l

def interior (n l : ℕ) : ℝ := 1 - spike 0 l - pair n 1 l

def mass (η : ZMod n → ℝ) (j : ℕ) : ℝ := 2 * power η (j : ZMod n)

def tail (η : ZMod n → ℝ) : ℝ := 1 - power η 0 - mass η 1

theorem price_mono {c d : ℕ → ℝ} (η : ZMod n → ℝ) (h : ∀ j < n, c j ≤ d j) :
    price η c ≤ price η d :=
  sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h _ l.val_lt) (power_nonneg _ _)

theorem price_spike (η : ZMod n → ℝ) {j : ℕ} (hj : j < n) :
    price η (spike j) = power η (j : ZMod n) := by
  have hv (l : ZMod n) : l.val = j ↔ l = (j : ZMod n) := by
    constructor
    · intro h
      rw [← h,ZMod.natCast_zmod_val]
    · rintro rfl
      exact ZMod.val_natCast_of_lt hj
  simp [price,spike,hv]

theorem price_pair (η : ZMod n → ℝ) {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    price η (pair n j) = mass η j := by
  have he : price η (pair n j) = price η (spike j) + price η (spike (n-j)) := by
    simp only [price,pair,mul_add,sum_add_distrib]
  rw [he,price_spike η hjn,price_spike η (by omega),Nat.cast_sub hjn.le,
    ZMod.natCast_self,zero_sub,power_neg,mass,two_mul]

theorem price_interior (hn : 1 < n) (hη : ∀ i, |η i| = 1) :
    price η (interior n) = tail η := by
  have he : price η (interior n) = ∑ l, power η l - price η (spike 0) - price η (pair n 1) := by
    simp only [price,interior,mul_sub,mul_one,sum_sub_distrib]
  rw [he,sum_power hη,price_spike η (by omega),Nat.cast_zero,price_pair η (by omega) hn]
  rfl

omit [NeZero n] in
theorem pair_eq {j l : ℕ} (hj : 2*j < n) (hl : l < n) :
    pair n j l = if min l (n-l) = j then 1 else 0 := by
  unfold pair spike
  split_ifs <;> norm_num <;> omega

omit [NeZero n] in
theorem interior_eq {l : ℕ} (hn : 2 < n) (hl : l < n) :
    interior n l = if 2 ≤ l ∧ l+2 ≤ n then 1 else 0 := by
  rw [interior,pair_eq (by omega) hl,spike]
  split_ifs <;> norm_num <;> omega

omit [NeZero n] in
theorem g_bound {j l : ℕ} (hn : 128 ≤ n) (hj : 2 ≤ j) (hj' : j ≤ 5)
    (hl : j ≤ min l (n-l)) :
    2 * g n l ≤ 256 / (((j : ℝ)+1) * (128-j+1)) := by
  have h₀ : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (j : ℝ) ≤ 5 := by exact_mod_cast hj'
  have h₃ : (j : ℝ) ≤ l := by exact_mod_cast (show j ≤ l by omega)
  have h₄ : (l : ℝ) + j ≤ n := by exact_mod_cast (show l + j ≤ n by omega)
  have h₅ : ((j : ℝ)+1)*(n-j+1) ≤ ((l : ℝ)+1)*(n-l+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]
  refine le_trans (mul_le_mul_of_nonneg_left (g_upper (by omega : 2 ≤ l) (by omega : l+2 ≤ n))
    zero_le_two) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ))
      (mul_pos (by positivity) (by linarith)) h₅) zero_le_two) ?_
  rw [← mul_div_assoc,div_mul_eq_div_div,div_mul_eq_div_div]
  have hp : 0 < (128 : ℝ)-j+1 := by linarith
  have hq : 0 < (n : ℝ)-j+1 := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ j))]

theorem scale_bound {l : ℕ} (hl : 2 ≤ l) (hln : l+2 ≤ n) :
    scale n l ^ 2 ≤ ((min l (n-l) : ℕ) / (((min l (n-l) : ℕ) : ℝ)+1))^2 := by
  apply (sq_le_sq₀ (scale_nonneg hl hln) (by positivity)).mpr
  rcases le_total l (n-l) with h | h
  · rw [min_eq_left h]
    exact scale_le hl hln
  · rw [min_eq_right h, ← scale_reflect hl hln]
    exact scale_le (by omega) (by omega)

theorem Lx_coarse (hn : 128 ≤ n) (hη : ∀ i, |η i| = 1) :
    Lx η ≤ 0.672 * tail η := by
  have h (l : ℕ) (hl : l < n) : 2 * g n l ≤ 0.672 * interior n l := by
    rw [interior_eq (by omega) hl]
    split
    · exact (g_bound (j := 2) hn (by omega) (by omega) (by omega : 2 ≤ min l (n-l))).trans
        (by norm_num)
    · rename_i he
      rw [g,ite_eq_right he]
      norm_num
  refine (price_mono (c := fun l => 2*g n l) (d := fun l => 0.672 * interior n l) η h).trans_eq ?_
  rw [← price_interior (by omega) hη]
  simp only [price,mul_left_comm _ (0.672 : ℝ),mul_sum]

theorem Ly_coarse (hn : 128 ≤ n) (hη : ∀ i, |η i| = 1) :
    Ly η ≤ tail η - 0.5 * mass η 2 := by
  let f := fun l => interior n l - 0.5 * pair n 2 l
  have h (l : ℕ) (hl : l < n) : scale n l ^ 2 ≤ f l := by
    unfold f
    rw [interior_eq (by omega) hl,pair_eq (by omega) hl]
    split
    · rename_i he
      refine (scale_bound he.1 he.2).trans ?_
      split
      · rename_i e
        rw [e]
        norm_num
      · rw [mul_zero,sub_zero]
        exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    · rename_i he
      rw [scale,g,ite_eq_right he,ite_eq_right (by omega : min l (n-l) ≠ 2)]
      norm_num
  refine (price_mono (c := fun l => scale n l ^ 2) (d := f) η h).trans_eq ?_
  rw [← price_interior (by omega) hη,← price_pair η (by omega) (by omega)]
  simp only [price,f,mul_sub,sum_sub_distrib,mul_left_comm _ (0.5 : ℝ),mul_sum]

theorem Lx_refined (hn : 128 ≤ n) (hη : ∀ i, |η i| = 1) :
    Lx η ≤ 0.345 * tail η + 0.327 * mass η 2 + 0.163 * mass η 3 + 0.065 * mass η 4 := by
  let f := fun l => 0.345 * interior n l + 0.327 * pair n 2 l + 0.163 * pair n 3 l +
      0.065 * pair n 4 l
  have h (l : ℕ) (hl : l < n) : 2 * g n l ≤ f l := by
    unfold f
    rw [interior_eq (by omega) hl,pair_eq (by omega) hl,pair_eq (by omega) hl,pair_eq (by omega) hl]
    by_cases he : 2 ≤ l ∧ l+2 ≤ n
    · rw [ite_eq_left he]
      by_cases h2 : min l (n-l) = 2
      · rw [h2]
        exact (g_bound hn (by decide : 2 ≤ 2) (by decide) h2.ge).trans (by norm_num)
      by_cases h3 : min l (n-l) = 3
      · rw [h3]
        exact (g_bound hn (by decide : 2 ≤ 3) (by decide) h3.ge).trans (by norm_num)
      by_cases h4 : min l (n-l) = 4
      · rw [h4]
        exact (g_bound hn (by decide : 2 ≤ 4) (by decide) h4.ge).trans (by norm_num)
      rw [ite_eq_right h2,ite_eq_right h3,ite_eq_right h4]
      exact (g_bound hn (by decide : 2 ≤ 5) (by decide)
        (by omega : 5 ≤ min l (n-l))).trans (by norm_num)
    rw [g,ite_eq_right he,ite_eq_right he,ite_eq_right (by omega : min l (n-l) ≠ 2),
      ite_eq_right (by omega : min l (n-l) ≠ 3),ite_eq_right (by omega : min l (n-l) ≠ 4)]
    norm_num
  refine (price_mono (c := fun l => 2*g n l) (d := f) η h).trans_eq ?_
  rw [← price_interior (by omega) hη,← price_pair η (by omega) (by omega),
    ← price_pair η (by omega) (by omega),← price_pair η (by omega) (by omega)]
  simp only [price,f,mul_add,sum_add_distrib,mul_left_comm _ (0.345 : ℝ),
    mul_left_comm _ (0.327 : ℝ),mul_left_comm _ (0.163 : ℝ),mul_left_comm _ (0.065 : ℝ),mul_sum]

theorem Ly_refined (hn : 128 ≤ n) (hη : ∀ i, |η i| = 1) :
    Ly η ≤ tail η - 0.4375 * mass η 3 - 0.30 * mass η 5 := by
  let f := fun l => interior n l - 0.4375 * pair n 3 l - 0.30 * pair n 5 l
  have h (l : ℕ) (hl : l < n) : scale n l ^ 2 ≤ f l := by
    unfold f
    rw [interior_eq (by omega) hl,pair_eq (by omega) hl,pair_eq (by omega) hl]
    split
    · rename_i he
      refine (scale_bound he.1 he.2).trans ?_
      by_cases h3 : min l (n-l) = 3
      · rw [h3]
        norm_num
      by_cases h5 : min l (n-l) = 5
      · rw [h5]
        norm_num
      rw [ite_eq_right h3,ite_eq_right h5,mul_zero,mul_zero,sub_zero,sub_zero]
      exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    · rename_i he
      rw [scale,g,ite_eq_right he,ite_eq_right (by omega : min l (n-l) ≠ 3),
        ite_eq_right (by omega : min l (n-l) ≠ 5)]
      norm_num
  refine (price_mono (c := fun l => scale n l ^ 2) (d := f) η h).trans_eq ?_
  rw [← price_interior (by omega) hη,← price_pair η (by omega) (by omega),
    ← price_pair η (by omega) (by omega)]
  simp only [price,f,mul_sub,sum_sub_distrib,mul_left_comm _ (0.4375 : ℝ),
    mul_left_comm _ (0.30 : ℝ),mul_sum]

end Erdos1045.Radial
