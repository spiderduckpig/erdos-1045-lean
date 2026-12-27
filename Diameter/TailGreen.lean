module

public import Diameter.Defs
public import Diameter.TailEnvelope
public import Diameter.OddCell

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

namespace Concentration

open Box.Green

variable {n m l : ℕ} {f : Fin (2*m) → ℝ}

def ratio (f : Fin (2*m) → ℝ) := sinc (2*m) 3 * mode f 3 / rho m

theorem mode_sq (f : Fin n → ℝ) (l : ℕ) : mode f l ^ 2 = Box.power f l :=
  Real.sq_sqrt (Box.power_nonneg f l)

theorem rho_pos (hm : 64 ≤ m) : 0 < rho m := zero_lt_one.trans_le (rho_lower hm)

theorem ratio_nonneg (hm : 64 ≤ m) (f : Fin (2*m) → ℝ) : 0 ≤ ratio f :=
  div_nonneg (mul_nonneg (sinc_pos (by decide) (by omega : 3 < 2*m)).le (Real.sqrt_nonneg _))
    (rho_pos hm).le

theorem ratio_le (hm : 64 ≤ m) (h : sinc (2*m) 3 * mode f 3 ≤ rho m) : ratio f ≤ 1 := by
  rw [ratio, div_le_one (rho_pos hm)]
  exact h

theorem third_power (hm : 64 ≤ m) (f : Fin (2*m) → ℝ) :
    Box.power f 3 = cap m 3 ^ 2 * ratio f ^ 2 := by
  have hs := sinc_pos (by decide : 0 < 3) (by omega : 3 < 2*m)
  have hr := rho_pos hm
  rw [← mode_sq, ← mul_pow, cap, ratio]
  field_simp

theorem high_power (hm : 64 ≤ m) (hl : l = 5 ∨ l = 7)
    {Y : ℝ} (hY : cap m l ^ 2 ≤ 1 + Y * invN (2*m) ^ 2)
    (h : sinc (2*m) l * mode f l ≤
      2 * (rho m - sinc (2*m) 3 * mode f 3) + sinc (2*m) 1 * mode f 1) :
    Box.power f l ≤ (1 + Y * invN (2*m) ^ 2) * (mode f 1 + 2 * (1 - ratio f)) ^ 2 := by
  have hs := sinc_pos (by omega : 0 < l) (by omega : l < 2*m)
  have hh : mode f l ≤ cap m l * (mode f 1 + 2 * (1 - ratio f)) := by
    have h₁ := (sinc_le (by decide : 0 < 1) (by omega : 1 < 2*m)).trans (rho_lower hm)
    have h₂ : rho m * ratio f = sinc (2*m) 3 * mode f 3 := by
      rw [ratio, mul_div_cancel₀ _ (rho_pos hm).ne']
    rw [cap, div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith only [h, h₂, mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ mode f 1 from Real.sqrt_nonneg _)]
  rw [← mode_sq]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hY (sq_nonneg _)

theorem upper_coarse (hm : 64 ≤ m) (hf : Box.IsSign (Box.amplitude (2*m)) f) :
    Box.V f ≤ coarse (invN (2*m)) (ratio f) (mode f 1) := by
  have hn : 128 ≤ 2*m := by omega
  have h₇ := Box.gamma_middle (m := m) (j := 7) (by decide : 2 ≤ 5) (by decide)
    (by decide) (by omega)
  have h₉ := Box.gamma_middle (m := m) (j := 9) (by decide : 2 ≤ 5) (by decide)
    (by decide) (by omega)
  have h := Box.V_upper_price (by omega) hf (price3 hn) (price5 hn)
    (h₇.trans (price5 hn)) (h₉.trans (price5 hn))
  rw [sub_self, zero_mul, zero_mul, add_zero, add_zero, third_power hm, ← mode_sq f 1] at h
  have h₀ := invN_nonneg (2*m)
  have h₁ := tiny hn
  have h₂ := mul_le_mul_of_nonneg_right (diff35 h₀ h₁ (cap3 hm)) (sq_nonneg (ratio f))
  have h₃ := mul_le_mul_of_nonneg_right (low5 h₁) (sq_nonneg (mode f 1))
  unfold coarse
  linarith only [h, h₂, h₃, mass5 h₀ h₁ (amplitude_square hm)]

theorem upper_fine (hm : 64 ≤ m) (hf : Box.IsSign (Box.amplitude (2*m)) f)
    (h₃ : sinc (2*m) 3 * mode f 3 ≤ rho m)
    (hh : ∀ l, l = 5 ∨ l = 7 → sinc (2*m) l * mode f l ≤
      2 * (rho m - sinc (2*m) 3 * mode f 3) + sinc (2*m) 1 * mode f 1) :
    Box.V f ≤ fine (invN (2*m)) (ratio f) (mode f 1) := by
  have hn : 128 ≤ 2*m := by omega
  have h := Box.V_upper_price (by omega) hf (price3 hn) (price5 hn) (price7 hn) (price9 hn)
  rw [third_power hm, ← mode_sq f 1] at h
  have hr := ratio_le hm h₃
  have h₅ := high_power hm (Or.inl rfl) (cap5 hm) (hh 5 (Or.inl rfl))
  have h₇ := high_power hm (Or.inr rfl) (cap7 hm) (hh 7 (Or.inr rfl))
  have h₀ := invN_nonneg (2*m)
  have h₁ := tiny hn
  have h₂ := mul_le_mul_of_nonneg_right (diff39 h₀ h₁ (cap3 hm)) (sq_nonneg (ratio f))
  have h₄ := absorb_high h₀ h₁ hr (show 0 ≤ mode f 1 from Real.sqrt_nonneg _) h₅ h₇
  unfold fine
  linarith only [h, h₂, h₄, mass9 h₀ h₁ (amplitude_square hm)]

theorem mode_lower (hm : 64 ≤ m) (hf : Box.IsSign (Box.amplitude (2*m)) f)
    (hl : lower (invN (2*m)) < Box.V f)
    (h₃ : sinc (2*m) 3 * mode f 3 ≤ rho m)
    (hh : ∀ l, l = 5 ∨ l = 7 → sinc (2*m) l * mode f l ≤
      2 * (rho m - sinc (2*m) 3 * mode f 3) + sinc (2*m) 1 * mode f 1) :
    0.93 * rho m < mode f 3 := by
  have h := ratio_lower (invN_nonneg (2*m)) (tiny (by omega)) (ratio_nonneg hm f)
    (hl.trans_le (upper_coarse hm hf)) (hl.trans_le (upper_fine hm hf h₃ hh))
  rw [ratio, lt_div_iff₀ (rho_pos hm)] at h
  exact h.trans_le (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (sinc_le (by decide) (by omega)))

theorem mode_of_cells (hm : 64 ≤ m) {s : Fin (2*m) → Bool} (h : Box.loss s ≤ 27)
    (h₃ : sinc (2*m) 3 * mode (Box.field s) 3 ≤ rho m)
    (hh : ∀ l, l = 5 ∨ l = 7 → sinc (2*m) l * mode (Box.field s) l ≤
      2 * (rho m - sinc (2*m) 3 * mode (Box.field s) 3) + sinc (2*m) 1 * mode (Box.field s) 1) :
    0.93 * rho m < mode (Box.field s) 3 :=
  mode_lower hm (Box.field_sign s) (lower_of_loss hm h) h₃ hh

end Concentration

theorem concentration {m : ℕ} (hm : 64 ≤ m) {s : Fin (2*m) → Bool} (h : Box.loss s ≤ 27) :
    0.93 * Box.Green.rho m < Box.Green.mode (Box.field s) 3 :=
  Concentration.mode_of_cells hm h (Box.Green.cell_three hm (Box.field_sign s))
    (fun _ hl => Box.Green.cell_high hm (Box.field_sign s) hl)

end Erdos1045.Tail
