module

public import Diameter.SmallSineBounds
public import Diameter.SmallTangent

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Set

variable {ι : Type*} {s : Finset ι} {a z w : ι → ℝ} {A Z : ℝ}

/-- The perspective inequality for the logarithmic remainder. -/
theorem phi_average (ha : ∀ i ∈ s, 0 < a i) (hz : ∀ i ∈ s, 0 < z i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : 0 < A) (hZ : 0 < Z)
    (h₁ : ∑ i ∈ s, w i * a i = A) (h₂ : ∑ i ∈ s, w i * z i = Z) :
    Φ (Z/A) ≤ ∑ i ∈ s, w i * a i / A * Φ (z i / a i) := by
  apply le_of_mul_le_mul_left _ hA
  have he : A * Φ (Z/A) = A*(Z/A-1-log (Z/A)) := rfl
  have h₃ (i : ι) (hi : i ∈ s) :
      w i * z i - w i * a i - w i * a i * log (Z/A) -
        (A/Z * (w i*z i) - w i*a i) ≤
        A * (w i * a i / A * Φ (z i / a i)) := by
    have h₄ := mass_log_le (hz i hi) (ha i hi) zero_lt_one (div_pos hA hZ)
    rw [one_mul,one_div,inv_div] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₄ (hw i hi)
    have h₆ : A * (w i * a i / A * Φ (z i / a i)) =
        w i * z i - w i * a i - w i * a i * log (z i / a i) := by
      unfold Φ
      have := ha i hi
      field_simp
    rw [h₆]
    linarith
  have h := sum_le_sum h₃
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,h₁,h₂,← mul_sum] at h
  rw [he]
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

/-- Charging the logarithm of a sum of spans to its constituent sine terms. -/
theorem transfer (ha : ∀ i ∈ s, a i ∈ Ioo 0 π) (hz : ∀ i ∈ s, z i ∈ Ioo 0 π)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : 0 < A) (hZ : 0 < Z)
    (h₁ : ∑ i ∈ s, w i * a i = A) (h₂ : ∑ i ∈ s, w i * z i = Z) :
    Φ (Z/A) ≤ ∑ i ∈ s, w i * a i / A * (B (a i) (z i) - (z i-a i)^2 / 6) := by
  refine (phi_average (fun i hi => (ha i hi).1) (fun i hi => (hz i hi).1)
    hw hA hZ h₁ h₂).trans ?_
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg (hw i hi) (ha i hi).1.le) hA.le)
  linarith [B_rebate (ha i hi) (hz i hi)]

theorem transfer_bound {b : ℝ} (ha : ∀ i ∈ s, a i ∈ Ioo 0 π)
    (hz : ∀ i ∈ s, z i ∈ Ioo 0 π) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hA : A ∈ Ioo 0 π) (hZ : Z ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) (hzb : Z ≤ b)
    (h₁ : ∑ i ∈ s, w i * a i = A) (h₂ : ∑ i ∈ s, w i * z i = Z) :
    B A Z ≤ (∑ i ∈ s, w i*a i/A*(B (a i) (z i) - (z i-a i)^2/6)) +
       U A b * (Z-A)^2 := by
  exact (B_upper hA hZ hb hzb).trans
    (add_le_add_left (transfer ha hz hw hA.1 hZ.1 h₁ h₂) _)

theorem B_change {a b p z : ℝ} (ha : a ∈ Ioo 0 π) (hp : p ∈ Ioo 0 (π/2))
    (hz : z ∈ Ioo 0 (π/2)) (hb : b ∈ Ioo 0 (π/2)) (hzb : z ≤ b) :
    L p b * (z-a)^2 ≤ B a z + (B p a - L p b * (a-p)^2) +
      (cos p / sin p - cos a / sin a - 2 * L p b * (a-p)) * (z-a) := by
  have hp' := sin_pos_of_mem_Ioo (half_pi_mem hp)
  have hz' := sin_pos_of_mem_Ioo (half_pi_mem hz)
  have ha' := sin_pos_of_mem_Ioo ha
  have he : B p z = B p a + B a z + (cos p/sin p - cos a/sin a)*(z-a) := by
    unfold B
    rw [log_div hp'.ne' hz'.ne',log_div hp'.ne' ha'.ne',log_div ha'.ne' hz'.ne']
    ring
  linarith [B_lower hp hz hb hzb]

end Erdos1045.Sine
