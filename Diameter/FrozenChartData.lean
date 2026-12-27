module

public import Diameter.Defs
public import Diameter.FrozenZero
public import Diameter.TailOmega
public import Diameter.EvenContactDefs
import Diameter.BuildAfterBaseMidpoint

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (mean omegaField)

variable {m : ℕ} [NeZero m] {θ : Fin (2*m) → ℝ} {v : ZMod (2*m) → ℂ}

theorem chart_turn (hn : 128 ≤ 2*m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hs : aS θ ≤ 8 / ((2*m:ℕ):ℝ)) (i : Fin (2*m)) :
    |applied (2*m) (omegaField θ i)| ≤ 3.267 / ((2*m:ℕ):ℝ) := by
  have h₀ : (128:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast hn
  have h₁ : (0:ℝ) < ((2*m:ℕ):ℝ) := by linarith only [h₀]
  have h₂ := Tail.omega_sup θ hp (aS₀ θ) (aS_sq θ).ge i
  have h₃ := hs.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h₀)
  rw [applied, ← add_div, abs_div, abs_of_pos h₁]
  apply div_le_div_of_nonneg_right _ h₁.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos pi_pos]
  linarith only [h₂, h₃, pi_lt_d4]

theorem chart_data (hn : 128 ≤ 2*m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hz : mean θ = 0) (hs : aS θ ≤ 8 / ((2*m:ℕ):ℝ)) (hv : Tail.Free v m)
    (hw : √(Erdos1045.Spectral.V (Tail.edgeReal v)) ≤ 5 / ((2*m:ℕ):ℝ)) :
    EvenContact.Data m θ v := by
  refine ⟨rfl, hn, ?_, ?_, hv, hw⟩
  · intro i
    have h := pow_le_pow_left₀ (abs_nonneg _) (chart_turn hn hp hs i) 2
    rw [sq_abs, div_pow] at h
    have hl := h.trans (div_le_div_of_nonneg_right (by norm_num : (3.267:ℝ)^2 ≤ 11)
      (sq_nonneg _))
    unfold EvenContact.D
    linarith only [hl, one_sub_sq_div_two_le_cos (x := applied (2*m) (omegaField θ i))]
  · intro i
    have ha := zero_angle (by omega) hp hz hs
    rw [EvenContact.h, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ha i, ha (i+1), abs_add_le (θ i) (θ (i+1))]

end Erdos1045.Frozen
