module

public import Diameter.Defs
public import Diameter.EvenContactDefs
public import Diameter.BoxChartSmooth

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

variable {n m : ℕ} [NeZero n] {θ q : Fin n → ℝ} {v : ZMod n → ℂ}

omit [NeZero n] in
theorem box_iff (q : Fin n → ℝ) : ‖q‖ ≤ 1.8 ↔ ∀ i, |q i| ≤ 1.8 := by
  simpa only [Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (x := q) (by norm_num : (0 : ℝ) ≤ 1.8))

theorem p_sub (v : ZMod n → ℂ) (x y : Fin n → ℝ) (i : Fin n) :
    |p v x i - p v y i| ≤ 2 * ‖x - y‖ := by
  have he : p v x i - p v y i = Tail.J n (x - y) i := by simp [p, map_sub]
  rw [he, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans (Tail.J_norm _)

namespace Data

variable (hd : Data m θ v) (s : Fin n → Bool)
include hd

theorem into (hq : ∀ i, |q i| ≤ 1.8) (i : Fin n) :
    |rhs s θ v q i| < 1.8 := by
  have he := Frozen.eps_pos hd.hn
  rw [rhs, abs_div, abs_mul, abs_σ, one_mul, abs_of_pos he, div_lt_iff₀ he, mul_comm]
  exact (hd.domain s hq i).G_eps

theorem contract (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1.8)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1.8) (i : Fin n) :
    |rhs s θ v x i - rhs s θ v y i| ≤ 1 / 2 * ‖x - y‖ := by
  have he := Frozen.eps_pos hd.hn
  have hl := (hd.domain s hx i).lipschitz (hd.domain s hy i).radius
  have hs : 54 * Frozen.kappa n / (n : ℝ)^2 ≤ 1 / 4 := by
    rw [mul_div_assoc, ← Box.Chart.small]
    linarith only [Box.Chart.small_bound (hd.domain s hx i).hn]
  rw [r, r, ← mul_sub, abs_mul, abs_mul, abs_σ, one_mul, abs_of_pos he] at hl
  rw [rhs, rhs, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_σ, one_mul,
      abs_of_pos he, div_le_iff₀ he]
  refine hl.trans ((mul_le_mul_of_nonneg_right hs
    (mul_nonneg he.le (abs_nonneg _))).trans ?_)
  have hp := mul_le_mul_of_nonneg_left (p_sub v x y i) he.le
  linarith only [hp]

theorem cube : Cube 1.8 (rhs s θ v) where
  nonneg := by norm_num
  into x hx := by
    refine (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1.8)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact hd.into s ((box_iff _).mp hx) i
  contract x hx y hy := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hd.contract s x ((box_iff _).mp hx) y ((box_iff _).mp hy) i

theorem bound (i : Fin n) : |solve s θ v i| < 1.8 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans_lt (hd.cube s).bound

theorem eq : solve s θ v = rhs s θ v (solve s θ v) := (hd.cube s).eq

theorem unique (hq : ∀ i, |q i| ≤ 1.8) (he : q = rhs s θ v q) :
    q = solve s θ v := (hd.cube s).unique ((box_iff _).mpr hq) he

end Data

end Erdos1045.EvenContact
