module

public import Diameter.Defs
public import Diameter.TailAmplitude

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

namespace Concentration

open Box.Green

variable {n m : ℕ} {v A c r y₅ y₇ : ℝ}

theorem price3 (hn : 128 ≤ n) : Box.gamma n 3 ≤ price (invN n) 3 9 :=
  price_upper hn ⟨by decide, by decide, by omega⟩ (by norm_num) (by norm_num)

theorem price5 (hn : 128 ≤ n) : Box.gamma n 5 ≤ price (invN n) 5 15 :=
  price_upper hn ⟨by decide, by decide, by omega⟩ (by norm_num) (by norm_num)

theorem price7 (hn : 128 ≤ n) : Box.gamma n 7 ≤ price (invN n) 7 21 :=
  price_upper hn ⟨by decide, by decide, by omega⟩ (by norm_num) (by norm_num)

theorem price9 (hn : 128 ≤ n) : Box.gamma n 9 ≤ price (invN n) 9 28 :=
  price_upper hn ⟨by decide, by decide, by omega⟩ (by norm_num) (by norm_num)

theorem low5 (hv : v ≤ 1 / 128) : 0.159 ≤ price v 5 15 := by
  norm_num [price]
  linarith only [hv, sq_nonneg (v - 1 / 128)]

theorem mass5 (hv : 0 ≤ v) (hv' : v ≤ 1 / 128)
    (ha : A ^ 2 / 2 ≤ 1.23371 + 2.25 * v ^ 2) :
    price v 5 15 * A ^ 2 / 2 ≤ 0.20562 - 1.233 * v + 19 * v ^ 2 := by
  have hp := low5 hv'
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ price v 5 15 by linarith)
  have h₂ : price v 5 15 ≤ 1 / 6 := by
    norm_num [price]
    linarith only [mul_le_mul_of_nonneg_right hv' hv, hv]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg v)
  linarith only [h₁, h₃, show price v 5 15 = 1 / 6 - v + 15 * v ^ 2 by norm_num [price],
    hv, sq_nonneg v]

theorem mass9 (hv : 0 ≤ v) (hv' : v ≤ 1 / 128)
    (ha : A ^ 2 / 2 ≤ 1.23371 + 2.25 * v ^ 2) :
    price v 9 28 * A ^ 2 / 2 ≤ 0.12338 - 1.233 * v + 35 * v ^ 2 := by
  have hp : 0 ≤ price v 9 28 := by
    norm_num [price]
    linarith only [hv', sq_nonneg v]
  have h₁ := mul_le_mul_of_nonneg_left ha hp
  have h₂ : price v 9 28 ≤ 1 / 10 := by
    norm_num [price]
    linarith only [mul_le_mul_of_nonneg_right hv' hv, hv]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg v)
  linarith only [h₁, h₃, show price v 9 28 = 1 / 10 - v + 28 * v ^ 2 by norm_num [price],
    hv, sq_nonneg v]

theorem cap3 (hm : 64 ≤ m) : cap m 3 ^ 2 ≤ 1 + 32 * invN (2*m) ^ 2 :=
  cap_square hm (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num)

theorem cap5 (hm : 64 ≤ m) : cap m 5 ^ 2 ≤ 1 + 85 * invN (2*m) ^ 2 :=
  cap_square hm (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num)

theorem cap7 (hm : 64 ≤ m) : cap m 7 ^ 2 ≤ 1 + 166 * invN (2*m) ^ 2 :=
  cap_square hm (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num)

theorem diff35 (hv : 0 ≤ v) (hv' : v ≤ 1 / 128)
    (h : A ^ 2 ≤ 1 + 32 * v ^ 2) :
    (price v 3 9 - price v 5 15) * A ^ 2 ≤ 1 / 12 := by
  have h₁ : 0 ≤ price v 3 9 - price v 5 15 := by
    norm_num [price]
    linarith only [tiny_sq hv hv']
  have h₂ := mul_le_mul_of_nonneg_left h h₁
  norm_num [price] at h₂ ⊢
  linarith only [h₂, sq_nonneg v, sq_nonneg (v ^ 2)]

theorem diff39 (hv : 0 ≤ v) (hv' : v ≤ 1 / 128)
    (h : A ^ 2 ≤ 1 + 32 * v ^ 2) :
    (price v 3 9 - price v 9 28) * A ^ 2 ≤ 0.15 - 14 * v ^ 2 := by
  have h₁ : 0 ≤ price v 3 9 - price v 9 28 := by
    norm_num [price]
    linarith only [tiny_sq hv hv']
  have h₂ := mul_le_mul_of_nonneg_left h h₁
  norm_num [price] at h₂ ⊢
  linarith only [h₂, sq_nonneg v, sq_nonneg (v ^ 2)]

theorem diff579 (hv : 0 ≤ v) (hv' : v ≤ 1 / 128)
    (h₅ : y₅ ≤ (1 + 85 * v ^ 2) * A ^ 2)
    (h₇ : y₇ ≤ (1 + 166 * v ^ 2) * A ^ 2) :
    (price v 5 15 - price v 9 28) * y₅ + (price v 7 21 - price v 9 28) * y₇ ≤
      (11 / 120 - 10 * v ^ 2) * A ^ 2 := by
  have hp : 0 ≤ price v 5 15 - price v 9 28 := by
    norm_num [price]
    linarith only [tiny_sq hv hv']
  have hq : 0 ≤ price v 7 21 - price v 9 28 := by
    norm_num [price]
    linarith only [tiny_sq hv hv']
  refine (add_le_add (mul_le_mul_of_nonneg_left h₅ hp) (mul_le_mul_of_nonneg_left h₇ hq)).trans ?_
  rw [← mul_assoc, ← mul_assoc (price v 7 21 - price v 9 28), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg A)
  norm_num [price]
  linarith only [sq_nonneg v, sq_nonneg (v^2)]

theorem absorb_high (hv : 0 ≤ v) (hv' : v ≤ 1 / 128) (hr : r ≤ 1) (hc : 0 ≤ c)
    (h₅ : y₅ ≤ (1 + 85 * v ^ 2) * (c + 2 * (1-r)) ^ 2)
    (h₇ : y₇ ≤ (1 + 166 * v ^ 2) * (c + 2 * (1-r)) ^ 2) :
    (price v 5 15 - price v 9 28) * y₅ + (price v 7 21 - price v 9 28) * y₇ -
      price v 9 28 * c ^ 2 ≤
      -(0.0025 * c ^ 2) + 11 / 30 * (1-r) * (c + (1-r)) := by
  have h₁ : 0.0025 ≤ price v 9 28 - (11 / 120 - 10 * v ^ 2) := by
    norm_num [price]
    linarith only [hv', sq_nonneg (v - 1 / 128)]
  have h₂ := mul_nonneg (sq_nonneg v)
    (mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hc (sub_nonneg.mpr hr)))
  linarith only [diff579 hv hv' h₅ h₇, mul_le_mul_of_nonneg_right h₁ (sq_nonneg c), h₂]

end Concentration

end Erdos1045.Tail
