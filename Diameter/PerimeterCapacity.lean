module

public import Diameter.PerimeterDifference
public import Diameter.PerimeterTerminal
public import Diameter.PerimeterRecurrence
public import Diameter.OddBridgeDefs
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

open Real Finset

variable {t x z Z : ℝ}

theorem corr_le (x : ℝ) : corr x ≤ 1 + (π*x)^2/15 := by
  have hp : 0.6579*15 ≤ π^2 := by nlinarith [Real.pi_gt_d6]
  unfold corr
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg x)]

theorem solution_capacity (ht : 0 < t) (hx : 0 < x) (hx' : x ≤ 1/4)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (he : t = x*z)
    (hZ : sin (π*x) * (((π*x)^2 - (π*t)^2) * (1+(π*x)^2/15) / 3) ≤ 2*(π*t) * Z) :
    1 + 3/2 * sin (π*x)^2 + sin (π*x)^2 * solution x ≤
      rate t x z * sin (π*x) * Z / 2 := by
  have hq : 0 < 1-z^2 := by nlinarith
  have hr := rate_nonneg ht.le hx hx' hz hz'
  have hd := sineSq_pos hx.le hx'
  have hc := corr_pos x
  have hl := sineLower_pos hx.le hx'
  have hs := sin_pi_lower hx.le hx'
  have hs' : 0 < sin (π*x) := lt_of_lt_of_le (by positivity) hs
  have hlb : 1 ≤ sin (π*x)^2 / (x^2 * sineSq x) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    simpa only [sineSq, mul_pow] using pow_le_pow_left₀ (by positivity) hs 2
  have heq : (π*x)^2 - (π*t)^2 = (π*x)^2 * (1-z^2) := by rw [he]; ring
  rw [heq] at hZ
  have hsZ : sin (π*x) * ((π*x)^2 * (1-z^2) * corr x / 3) ≤ 2*(π*t) * Z := by
    refine le_trans ?_ hZ
    gcongr
    exact corr_le x
  calc
    _ ≤ sin (π*x)^2 / (x^2 * sineSq x) + 3/2 * sin (π*x)^2 +
        sin (π*x)^2 * solution x := by linarith only [hlb]
    _ = rate t x z * sin (π*x) * (sin (π*x) * ((π*x)^2 * (1-z^2) * corr x / 3))
        / (2*(π*t)) / 2 := by
      unfold rate amplitude numer solution
      field_simp
      ring
    _ ≤ rate t x z * sin (π*x) * (2*(π*t)*Z) / (2*(π*t)) / 2 := by gcongr
    _ = _ := by field_simp

theorem terminal_compare (ht : 0 ≤ t) (ht' : t ≤ 1/256) (m : ℕ) (hm : m ≤ 3) :
    solution ((1 - m*t + 4*t)/4) ≤ solution ((1 - m*t)/4) := by
  have hm' : (m : ℝ) ≤ 3 := by exact_mod_cast hm
  have hy : 0 < (1 - m*t)/4 := by nlinarith
  have hz : 0 < (1 - m*t + 4*t)/4 := by linarith
  unfold solution
  rw [div_le_div_iff₀ (pow_pos hz 3) (pow_pos hy 3)]
  have hh : 0 ≤ profile ((1 - m*t)/4) * (1 - m*t + 4*t)^3 -
      profile ((1 - m*t + 4*t)/4) * (1 - m*t)^3 := by
    interval_cases m
    · exact_mod_cast boundary0 ht ht'
    · exact_mod_cast boundary1 ht ht'
    · exact_mod_cast boundary2 ht ht'
    · exact_mod_cast boundary3 ht ht'
  linarith only [hh]

variable {n k j : ℕ} [NeZero n]

def step (n : ℕ) : ℝ := 1 / (n : ℝ)

def frac (n k : ℕ) : ℝ := (k : ℝ) / n

def beta (n k : ℕ) : ℝ := rate (step n) (frac n k) (1 / (k : ℝ))

def super (n k : ℕ) : ℝ := solution (frac n k)

theorem step_pos (n : ℕ) [NeZero n] : 0 < step n := by
  have hn := NeZero.pos n
  unfold step
  positivity

omit [NeZero n] in
theorem step_le (hn : 256 ≤ n) : step n ≤ 1/256 := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by norm_num) hn'

theorem frac_nonneg (n k : ℕ) : 0 ≤ frac n k := by unfold frac; positivity

theorem frac_pos (hk : 0 < k) : 0 < frac n k := by
  have hn := NeZero.pos n
  unfold frac
  positivity

theorem frac_mono (n : ℕ) (h : j ≤ k) : frac n j ≤ frac n k :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem frac_le (hk : k ≤ n/4) : frac n k ≤ 1/4 := by
  have hn := NeZero.pos n
  unfold frac
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast (show k*4 ≤ n by omega)

theorem recip_le (hk : 2 ≤ k) : 1 / (k : ℝ) ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)

theorem step_eq (hk : 0 < k) : step n = frac n k * (1 / (k : ℝ)) := by
  have hn := NeZero.pos n
  unfold step frac
  field_simp

theorem angle_eq (n k : ℕ) : angle n k = π * frac n k := by
  unfold angle frac
  ring

theorem angle_one (n : ℕ) : angle n 1 = π * step n := by
  unfold angle step
  push_cast
  ring

theorem super_terminal (hn : 256 ≤ n) :
    0 ≤ super n (n/4+1) ∧ super n (n/4+1) ≤ super n (n/4) := by
  have ht := step_le hn
  have ht₀ := (step_pos n).le
  have hr : frac n (n/4) = (1 - (n%4 : ℕ)*step n)/4 := by
    have he : ((n%4 : ℕ) : ℝ) + 4 * ((n/4 : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n 4
    have hp := NeZero.pos n
    unfold frac step
    field_simp
    linarith
  have hr' : frac n (n/4+1) = (1 - (n%4 : ℕ)*step n + 4*step n)/4 := by
    have he : frac n (n/4+1) = frac n (n/4) + step n := by
      unfold frac step
      push_cast
      ring
    linarith only [he, hr]
  constructor
  · have hh : frac n (n/4+1) ≤ 65/256 := by
      have hg : 0 ≤ ((n%4 : ℕ) : ℝ)*step n := by positivity
      linarith only [hr', ht, hg]
    exact div_nonneg (profile_pos (frac_nonneg _ _) hh) (pow_nonneg (frac_nonneg _ _) 3)
  · unfold super
    rw [hr', hr]
    exact terminal_compare ht₀ ht (n%4) (by omega)

end Erdos1045.Perimeter.Uniform
