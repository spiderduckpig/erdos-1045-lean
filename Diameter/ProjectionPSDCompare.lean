module

public import Diameter.ProjectionPSDError
import Diameter.BuildAfterIntervalFast

/-!
# Certification of a real two-dimensional quadratic form from rounded entries
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

variable {n h : ℕ} {p q r : ℝ} {P Q R : ℤ}

theorem compare_sound (hp : Near (10^53) p P) (hq : Near (10^53) q Q)
    (hr : Near (10^53) r R) (hc : compareRow n h P Q R = true) :
    MatrixCheck n h p q r := by
  unfold Near at hp hq hr
  unfold MatrixCheck
  simp only [compareRow] at hc
  by_cases he : h = 1
  · rw [ite_eq_left he,decide_eq_true_eq] at hc
    rw [ite_eq_left he]
    have hm : 3*(10:ℝ)^53 ≤ (P:ℝ)+Q+R := by exact_mod_cast hc
    linarith only [(abs_le.mp hp).1,(abs_le.mp hq).1,(abs_le.mp hr).1,hm]
  rw [ite_eq_right he,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at hc
  rw [ite_eq_right he]
  obtain ⟨⟨ha,hb⟩,hd⟩ := hc
  have ha' : (10:ℝ)^53 ≤ P := by exact_mod_cast ha
  have hb' : (10:ℝ)^53 ≤ R := by exact_mod_cast hb
  have h₁ : (P:ℝ)-10^53 ≤ 10^61*p := by linarith only [(abs_le.mp hp).1]
  have h₂ : (R:ℝ)-10^53 ≤ 10^61*r := by linarith only [(abs_le.mp hr).1]
  refine ⟨by linarith only [ha',h₁], by linarith only [hb',h₂],fun he' => ?_⟩
  have ht := hd.resolve_left he'
  have ht' : (|(Q:ℝ)| + 10^53)^2 ≤ 4 * ((P:ℝ)-10^53) * ((R:ℝ)-10^53) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast ht
  have hm : |10^61*q| ≤ |(Q:ℝ)| + 10^53 := by
    have hs := abs_add_le (10^61*q - (Q:ℝ)) (Q:ℝ)
    rw [sub_add_cancel] at hs
    linarith
  have hm' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hm'
  have hu := mul_le_mul h₁ h₂ (sub_nonneg.mpr hb') ((sub_nonneg.mpr ha').trans h₁)
  linarith only [hm',ht',hu]

end Erdos1045.Cone.Plain.PSD
