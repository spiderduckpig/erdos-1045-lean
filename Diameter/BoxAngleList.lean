module

public import Diameter.Defs
public import Diameter.BoxAngleDeriv
public import Diameter.FrozenChartData

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart

open Real Frozen Tail EvenContact

variable {n : ℕ} [NeZero n] {η : Fin n → ℝ}

theorem omega_unit_sq (hu : aS η ≤ 1) :
    mean (fun i => omegaField η i ^ 2) ≤ 8 / (n : ℝ) := by
  have he := omega_mean η (S := 1) ((aS_sq η).symm.trans_le (pow_le_pow_left₀ (aS₀ η) hu 2))
  simpa only [one_pow, mul_one] using he

theorem omega_unit_rms (hu : aS η ≤ 1) : RMS (omegaField η) (2.8285 / √(n : ℝ)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨by positivity, (omega_unit_sq hu).trans ?_⟩
  rw [div_pow, sq_sqrt hp.le]
  exact div_le_div_of_nonneg_right (by norm_num) hp.le

theorem h_rms {a : ℝ} (ha : RMS η a) : RMS (h η) a := by
  have he : RMS (fun i => η (i + 1)) a := by
    refine ⟨ha.pos, ?_⟩
    have hf := ha.sq
    unfold mean at hf ⊢
    rwa [show (∑ i, η (i + 1) ^ 2) = ∑ i, η i ^ 2 from
      Equiv.sum_comp (Equiv.addRight 1) (fun i => η i ^ 2)]
  have hh := (ha.add he).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [show 1 / 2 * (a + a) = a by ring] at hh
  change RMS (fun i => (η i + η (i + 1)) / 2) a
  simpa only [div_eq_inv_mul, mul_one] using hh

theorem D₂_point (θ₀ η : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    |D₂ θ₀ η x i| ≤ 2 / (n : ℝ) ^ 2 * omegaField η i ^ 2 := by
  rw [D₂_eq, abs_mul, abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    abs_pow, sq_abs, div_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2)
    (abs_cos_le_one _)) (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
  exact le_of_eq (by ring)

theorem D₂_mean (θ₀ : Fin n → ℝ) (x : ℝ) (hu : aS η ≤ 1) :
    mean (fun i => |D₂ θ₀ η x i|) ≤ 32 / (2 * (n : ℝ) ^ 3) := by
  refine (mean_le (D₂_point θ₀ η x)).trans ?_
  rw [mean_mul]
  refine (mul_le_mul_of_nonneg_left (omega_unit_sq hu) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Erdos1045.Box.Chart
