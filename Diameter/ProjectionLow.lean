module

public import Diameter.ProjectionHarmonics
public import Mathlib.Tactic.LinearCombination

/-!
# Exact difference equation for the lowest bridge frequencies
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

def coeff (n : ℕ) (c : ℝ) (l : ℕ) := H n (shortWeight n (n/4) (fun _ => c)) l

def tailQ (n l : ℕ) : ℝ :=
  ∑ j ∈ Ioc (n/4) (n/2), weight n j * Q n j l

variable {n l j : ℕ} [NeZero n]

theorem coeff_eq (hn : 4 ≤ n) (c : ℝ) (l : ℕ) :
    coeff n c l = tailQ n l - c * ∑ j ∈ Ioc 0 (n/4), ss n l j := by
  unfold coeff H
  simp only [sub_mul, sum_sub_distrib]
  rw [decompose (fun j => Q n j l) (cutoff_lt hn)]
  have he : ∑ j ∈ layers n, shortWeight n (n/4) (fun _ => c) j * Q n j l =
      (∑ j ∈ Ioc 0 (n/4), Q n j l) + c * ∑ j ∈ Ioc 0 (n/4), ss n l j := by
    rw [layers_eq, ← sum_Ioc_consecutive _ (Nat.zero_le (n/4)) (by omega : n/4 ≤ n/2)]
    have ht : ∑ j ∈ Ioc (n/4) (n/2), shortWeight n (n/4) (fun _ => c) j * Q n j l = 0 :=
      sum_eq_zero fun j hj => by
        rw [shortWeight, ite_eq_right (mem_Ioc.mp hj).1.not_ge, zero_mul]
    rw [ht, add_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi₀, hi₁⟩ := mem_Ioc.mp hi
    have hs := (sin_angle_pos (n := n) hi₀ (by omega)).ne'
    rw [shortWeight, ite_eq_left hi₁, Q, ss]
    field_simp
  rw [he, tailQ]
  ring

theorem coeff_formula (hn : 4 ≤ n) (c : ℝ) (hl : 0 < l) (hl' : l ≤ n/2) :
    coeff n c l = tailQ n l - c * ((2*((n/4:ℕ):ℝ) + 1 - dir n (n/4) l)/4) := by
  rw [coeff_eq hn, sum_ss _ (sin_angle_pos hl hl').ne']

private theorem sin_step (x y : ℝ) :
    sin (x+y)^2 - 2*sin x^2 + sin (x-y)^2 = 2*cos (2*x)*sin y^2 := by
  rw [sin_add, sin_sub, cos_two_mul_eq_one_sub]
  linear_combination 2 * sin x ^ 2 * sin_sq_add_cos_sq y +
    2 * sin y ^ 2 * sin_sq_add_cos_sq x

theorem Q_step (hj : j ∈ layers n) (l : ℕ) :
    Q n j (l+2) - 2 * Q n j (l+1) + Q n j l = 2 * cs n (l+1) j := by
  obtain ⟨hj₀,hj₁⟩ := mem_layers.mp hj
  have hs := (sin_angle_pos hj₀ hj₁).ne'
  have h₁ : angle n (j*(l+2)) = angle n (j*(l+1)) + angle n j := by
    rw [← angle_add, show j*(l+2) = j*(l+1)+j by ring]
  have h₂ : angle n (j*l) = angle n (j*(l+1)) - angle n j := by
    rw [show j*(l+1) = j*l+j by ring, angle_add, add_sub_cancel_right]
  rw [Q, Q, Q, cs, h₁, h₂, div_pow, div_pow, div_pow, ← mul_div_assoc, ← sub_div, ← add_div,
    sin_step, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs)]

theorem tailQ_step (hn : 4 ≤ n) (hl : l+1 ≤ n/2) :
    tailQ n (l+2) - 2 * tailQ n (l+1) + tailQ n l = -dir n (n/4) (l+1) := by
  have hh := tail_cs (show 0 < l+1 by omega) hl (cutoff_lt hn)
  have h₁ :
      tailQ n (l+2) - 2 * tailQ n (l+1) + tailQ n l =
        2 * ∑ j ∈ Ioc (n/4) (n/2), weight n j * cs n (l+1) j := by
    unfold tailQ
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hl' : i ∈ layers n := mem_layers.mpr
      ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2⟩
    linarith only [congrArg (fun t => weight n i * t) (Q_step hl' l)]
  rw [h₁, hh]
  ring

theorem tailQ_one (hn : 4 ≤ n) :
    tailQ n 1 = ((n:ℝ)-1)/2 - ((n/4:ℕ):ℝ) := by
  rw [← tail_count (by omega : 2 ≤ n) (cutoff_lt hn)]
  refine sum_congr rfl fun i hi => ?_
  rw [Q_one (mem_layers.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1,
    (mem_Ioc.mp hi).2⟩), mul_one]

theorem tailQ_zero (n : ℕ) : tailQ n 0 = 0 := by simp [tailQ]

/-- All low-frequency tests use only five Dirichlet kernel bounds. -/
theorem low (hn : 1024 ≤ n) :
    0.18 * n < coeff n 1.5 1 ∧ coeff n 1.5 2 < 0 ∧
    coeff n 1.5 3 < 0.04 * n ∧ coeff n 1.5 4 < 0 ∧ coeff n 1.5 5 < 0.04 * n := by
  have h : 4 ≤ n := by omega
  have hn' : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlo := quarter_low n
  have hhi := quarter_high n
  have h₁ := dir_one_lower hn
  obtain ⟨h₂,h₂'⟩ := abs_le.mp (dir_even (n := n) (by decide : 0 < 2) (by omega) (by decide))
  obtain ⟨h₃,h₃'⟩ := abs_le.mp (short_dir_abs hn (by decide : 0 < 3) (by decide)
    (by norm_num : (0:ℝ) ≤ 0.107) (by norm_num))
  obtain ⟨h₄,h₄'⟩ := abs_le.mp (dir_even (n := n) (by decide : 0 < 4) (by omega) (by decide))
  have h₅ := (abs_le.mp (short_dir_abs hn (by decide : 0 < 5) (by decide)
    (by norm_num : (0:ℝ) ≤ 0.064) (by norm_num))).2
  have a := tailQ_zero n
  have b := tailQ_one h
  have c := tailQ_step (l := 0) h (by omega)
  have d := tailQ_step (l := 1) h (by omega)
  have e := tailQ_step (l := 2) h (by omega)
  have f := tailQ_step (l := 3) h (by omega)
  norm_num at c d e f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [coeff_formula h _ (by decide) (by omega)]
    linarith

end Erdos1045.Projection.Bridge
