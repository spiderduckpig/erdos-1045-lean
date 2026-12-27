module

public import Diameter.Defs
public import Diameter.FrozenTurn
import Diameter.BuildAfterIntervalNodes

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Word (cis cis_neg cis_arg)

theorem opposite_diagonal {x : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ‖x‖ = 2) (h' : ‖4 * (c : ℂ) - x‖ ≤ 2) : 2 * c ≤ x.re := by
  have h₁ := congrArg (fun y : ℝ => y ^ 2) h
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [sq_norm] at h₁
  rw [sq_norm, Complex.sub_re, Complex.sub_im, show 4 * (c : ℂ) = ((4 * c : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re, Complex.ofReal_im] at h₂
  apply le_of_mul_le_mul_left _ hc
  linarith only [h₁,h₂]

variable {n : ℕ} {σ q p ω h : ℝ}

def contact (n : ℕ) (σ q p ω h : ℝ) : ℂ :=
  2 * (cos (applied n ω) : ℂ) +
    (σ : ℂ) * (eps n : ℂ) * ((q : ℂ) + (p : ℂ) * Complex.I) * cis (-h)

theorem contact_re (n : ℕ) (σ q p ω h : ℝ) :
    (contact n σ q p ω h).re =
      2 * cos (applied n ω) + σ * eps n * (q * cos h + p * sin h) := by
  simp [contact, -Complex.ofReal_cos, Complex.mul_re, Complex.mul_im, cis_re, cis_im]
  ring

theorem contact_im (n : ℕ) (σ q p ω h : ℝ) :
    (contact n σ q p ω h).im = σ * eps n * (p * cos h - q * sin h) := by
  simp [contact, -Complex.ofReal_cos, Complex.mul_re, Complex.mul_im, cis_re, cis_im]
  ring

theorem slot_of_contact (hs : |σ| = 1) (hc : 0 < cos (applied n ω))
    (h₁ : ‖contact n σ q p ω h‖ = 2)
    (h₂ : ‖4 * (cos (applied n ω) : ℂ) - contact n σ q p ω h‖ ≤ 2) :
    Slot n σ q p ω h (contact n σ q p ω h).arg := by
  have h₃ := Complex.norm_mul_cos_arg (contact n σ q p ω h)
  have h₄ := Complex.norm_mul_sin_arg (contact n σ q p ω h)
  rw [h₁] at h₃ h₄
  refine ⟨hs, ?_, ?_, ?_⟩
  · linarith only [opposite_diagonal hc h₁ h₂, h₃]
  · rw [contact_re] at h₃
    linarith only [h₃]
  · rw [contact_im] at h₄
    exact h₄.symm

theorem contact_factor {u A B : ℂ}
    (ha : A = u * cis h * (2 * (cos (applied n ω) : ℂ)))
    (hb : B = u * (eps n : ℂ) * ((q : ℂ) + (p : ℂ) * Complex.I)) :
    A + (σ : ℂ) * B = u * cis h * contact n σ q p ω h ∧
    A - (σ : ℂ) * B =
      u * cis h * (4 * (cos (applied n ω) : ℂ) - contact n σ q p ω h) := by
  rw [contact, cis_neg, ha, hb]
  have hne := Word.cis_ne_zero h
  constructor <;> field_simp
  ring

theorem slot_of_diagonals {u A B : ℂ} (hu : ‖u‖ = 1) (hs : |σ| = 1)
    (hc : 0 < cos (applied n ω))
    (ha : A = u * cis h * (2 * (cos (applied n ω) : ℂ)))
    (hb : B = u * (eps n : ℂ) * ((q : ℂ) + (p : ℂ) * Complex.I))
    (h₁ : ‖A + (σ : ℂ) * B‖ = 2) (h₂ : ‖A - (σ : ℂ) * B‖ ≤ 2) :
    Slot n σ q p ω h (contact n σ q p ω h).arg := by
  obtain ⟨he,hf⟩ := contact_factor (σ := σ) ha hb
  rw [he, norm_mul, norm_mul, hu, cis_norm, one_mul, one_mul] at h₁
  rw [hf, norm_mul, norm_mul, hu, cis_norm, one_mul, one_mul] at h₂
  exact slot_of_contact hs hc h₁ h₂

end Erdos1045.Frozen
