module

public import Diameter.FourierJointLayers
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sector, remainder and chord bounds for the joint quadratic form
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Joint

open Real

variable {m : ℕ}

theorem scalar (hl : 11 ≤ m) (hu : m ≤ 16) (i j : Fin (2*m)) (hij : j < i) :
    let t := ticks m
    ∃ d h L K c : ℝ, Filters.DiskPrice (Word.angles (2*m) i j) (Word.radii (2*m) i j)
        (coeff t.x i j) d h L K c (coeff t.l i j) (coeff t.k i j) ∧
      (coeff t.x i j)^2/2 + ((coeff t.x i j)^2/scaled t.ae + (coeff t.x i j)^4/scaled t.ao) /
        (1-(coeff t.x i j)^2)^2 ≤ coeff t.D i j := by
  obtain ⟨ha,ha'⟩ := Word.layer_bounds hij
  have hh := layer_checked hl hu ha (by omega)
  simp only [checkLayer, Bool.and_eq_true] at hh
  have hd := disk_sound hh.1.1
  have he := (error_sound hh.1.2).2.2
  simp only [radiusRat_eq] at hd he
  exact ⟨_,_,_,_,_,hd,he⟩

theorem scalar_sine (hl : 11 ≤ m) (hu : m ≤ 16) (i j : Fin (2*m)) (hij : j < i) :
    let k := Word.layer i j
    let n := ((2*m:ℕ):ℝ)
    2.73 / n * (min k (m-k):ℕ) * sin (π/n) ≤ coeff (ticks m).x i j * sin (π*k/n) := by
  obtain ⟨ha,ha'⟩ := Word.layer_bounds hij
  have hh := layer_checked hl hu ha (by omega)
  simp only [checkLayer, Bool.and_eq_true] at hh
  have hv := sine_sound (even_two_mul m) (by omega) (by omega) ha'
    (disk_sound hh.1.1).positive hh.2
  rw [radiusRat_eq, show (2*m)/2 = m by omega] at hv
  exact hv

theorem scalar_pos (hl : 11 ≤ m) (hu : m ≤ 16) :
    0 < scaled (ticks m).ae ∧ 0 < scaled (ticks m).ao := by
  have hh := layer_checked hl hu (by decide : 1 ≤ 1) (by omega)
  simp only [checkLayer, Bool.and_eq_true] at hh
  have hv := error_sound hh.1.2
  simp only [radiusRat_eq] at hv
  exact ⟨hv.1,hv.2.1⟩

theorem scalar_sector (hl : 11 ≤ m) (hu : m ≤ 16) :
    0 < scaled (ticks m).d ∧ scaled (ticks m).d < scaled (ticks m).c := by
  have hh : 0 < (ticks m).d ∧ (ticks m).d < (ticks m).c := by
    interval_cases m <;> decide +kernel
  unfold scaled
  exact ⟨div_pos (by exact_mod_cast hh.1) (by positivity),
    div_lt_div_of_pos_right (by exact_mod_cast hh.2) (by positivity)⟩

theorem scalar_amp (hl : 11 ≤ m) (_hu : m ≤ 16) :
    3 * (amp m)^2 ≤ (2.73:ℝ)^2 := by
  have hm : (11:ℝ) ≤ m := by exact_mod_cast hl
  have hm₀ : (0:ℝ) < m := by linarith
  have hp : 0 ≤ step m / 2 := by unfold step; positivity
  have hu : step m / 2 ≤ 0.072 := by
    unfold step
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by positivity)]
    linarith only [hm, pi_lt_d4]
  have hc : 0.9974 ≤ cos (step m/2) := by
    linarith only [pow_le_pow_left₀ hp hu 2, one_sub_sq_div_two_le_cos (x := step m/2)]
  have hc₀ : 0 < cos (step m/2) := by linarith
  have ha : 0 ≤ amp m := by
    rw [amp, tan_eq_sin_div_cos]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [pi_gt_three])
    positivity
  have hb : amp m ≤ 1.576 := by
    rw [amp, tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ hc₀]
    have he : 2 * (m:ℝ) * (step m/2) = π/2 := by unfold step; field_simp
    linarith only [mul_le_mul_of_nonneg_left (Real.sin_le hp)
      (by positivity : (0:ℝ) ≤ 2*m), he, hc, pi_lt_d4]
  linarith only [pow_le_pow_left₀ ha hb 2]

end Erdos1045.Secant.Joint
