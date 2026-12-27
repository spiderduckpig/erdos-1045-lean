module

public import Diameter.Defs
public import Diameter.BoxAngleList

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart

open Real Frozen Tail EvenContact

variable {m : ℕ} [NeZero m] {θ₀ η : Fin (2 * m) → ℝ} {x : ℝ}

theorem h₁_sup (θ₀ : Fin (2 * m) → ℝ) (x : ℝ) (hn : 128 ≤ 2 * m)
    (hpη : ∀ i, η (i + Word.half m) = η i) (hzη : mean η = 0) (hu : aS η ≤ 1)
    (i : Fin (2 * m)) :
    |h₁ θ₀ η x i| ≤ 4.3 * kappa ((2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
  let n := ((2 * m : ℕ) : ℝ)
  have hp : 0 < n := by unfold n; positivity
  have hk : 0 ≤ kappa n := sqrt_nonneg _
  have hv (j : Fin (2 * m)) : |η j| ≤ 4.3 * kappa n / n := by
    rw [le_div_iff₀ hp, mul_comm]
    exact (zero_peak (by omega) hpη hzη j).trans (mul_le_of_le_one_right (by positivity) hu)
  rw [h₁_eq, h, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith only [hv i, hv (i + 1), abs_add_le (η i) (η (i + 1))]

theorem h₁_rms (θ₀ : Fin (2 * m) → ℝ) (x : ℝ) (hn : 128 ≤ 2 * m)
    (hpη : ∀ i, η (i + Word.half m) = η i) (hzη : mean η = 0) (hu : aS η ≤ 1) :
    RMS (h₁ θ₀ η x) (1.01 / ((2 * m : ℕ) : ℝ)) := by
  rw [show h₁ θ₀ η x = h η from funext (h₁_eq θ₀ η x)]
  exact h_rms ((zero_rms (by omega) hpη hzη).mono
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hu) (by positivity)))

theorem omega_unit_sup (hpη : ∀ i, η (i + Word.half m) = η i) (hu : aS η ≤ 1)
    (i : Fin (2 * m)) : |omegaField η i| ≤ 2 := by
  exact (omega_sup η hpη (aS₀ η) (aS_sq η).ge i).trans (mul_le_of_le_one_right (by norm_num) hu)

theorem D₁_point (hn : 128 ≤ 2 * m)
    (hθ : ∀ i, (θ₀ + x • η) (i + Word.half m) = (θ₀ + x • η) i)
    (hs : aS (θ₀ + x • η) ≤ 8 / ((2 * m : ℕ) : ℝ)) (i : Fin (2 * m)) :
    |D₁ θ₀ η x i| ≤ (2 * 3.267 / ((2 * m : ℕ) : ℝ) ^ 2) * |omegaField η i| := by
  have hp : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  rw [D₁_eq, abs_mul, abs_neg, abs_mul, abs_div, abs_of_pos hp,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have ha := abs_sin_le_abs.trans (chart_turn hn hθ hs i)
  calc
    _ ≤ 2 * (3.267 / ((2 * m : ℕ) : ℝ)) * (|omegaField η i| / ((2 * m : ℕ) : ℝ)) := by
      gcongr
    _ = _ := by ring

theorem D₁_sup (hn : 128 ≤ 2 * m)
    (hθ : ∀ i, (θ₀ + x • η) (i + Word.half m) = (θ₀ + x • η) i)
    (hpη : ∀ i, η (i + Word.half m) = η i)
    (hs : aS (θ₀ + x • η) ≤ 8 / ((2 * m : ℕ) : ℝ)) (hu : aS η ≤ 1)
    (i : Fin (2 * m)) : |D₁ θ₀ η x i| ≤ 13.1 / ((2 * m : ℕ) : ℝ) ^ 2 := by
  refine (D₁_point hn hθ hs i).trans ?_
  refine (mul_le_mul_of_nonneg_left (omega_unit_sup hpη hu i) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem D₁_rms (hn : 128 ≤ 2 * m)
    (hθ : ∀ i, (θ₀ + x • η) (i + Word.half m) = (θ₀ + x • η) i)
    (hs : aS (θ₀ + x • η) ≤ 8 / ((2 * m : ℕ) : ℝ)) (hu : aS η ≤ 1) :
    RMS (D₁ θ₀ η x) (18.51 / (((2 * m : ℕ) : ℝ) ^ 2 * √((2 * m : ℕ) : ℝ))) := by
  refine (((omega_unit_rms hu).abs_list.smul
    (show 0 ≤ 2 * 3.267 / ((2 * m : ℕ) : ℝ) ^ 2 by positivity)).major
      (D₁_point hn hθ hs)).mono ?_
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem D₂_rms (θ₀ : Fin (2 * m) → ℝ) (x : ℝ)
    (hpη : ∀ i, η (i + Word.half m) = η i) (hu : aS η ≤ 1) :
    RMS (D₂ θ₀ η x) (4 * 5.657 / (2 * ((2 * m : ℕ) : ℝ) ^ 2 * √((2 * m : ℕ) : ℝ))) := by
  have he := (omega_unit_rms hu).square (by norm_num : (0 : ℝ) ≤ 2) (omega_unit_sup hpη hu)
  refine ((he.smul (show 0 ≤ 2 / ((2 * m : ℕ) : ℝ) ^ 2 by positivity)).major
    (D₂_point θ₀ η x)).mono ?_
  exact le_of_eq (by ring)

end Erdos1045.Box.Chart
