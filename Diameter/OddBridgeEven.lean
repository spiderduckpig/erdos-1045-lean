module

public import Diameter.Defs
public import Diameter.OddBridgePrice
public import Diameter.OddProduct

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter Spectral
open scoped Real

variable {n : ℕ} [NeZero n] {ω : ℕ → ℝ} {G : ℝ}

theorem Q_even_order (he : Even n) (l : ℕ) :
    Q n (n / 2) l = if Even l then 0 else 1 := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have hm : ((n / 2 : ℕ) : ℝ) * 2 = n := by
    exact_mod_cast (show n / 2 * 2 = n by have := Nat.even_iff.mp he; omega)
  have ha : angle n (n / 2) = π / 2 := by
    rw [angle, div_eq_div_iff hn two_ne_zero, mul_assoc, hm]
  have hb : angle n (n / 2 * l) = π / 2 * l := by
    rw [← ha, angle, angle, Nat.cast_mul]
    ring
  rw [Q, ha, hb, Real.sin_pi_div_two, div_one]
  split
  · rename_i hl
    obtain ⟨k, hk⟩ := hl
    rw [hk, Nat.cast_add, show π / 2 * ((k : ℝ) + k) = k * π by ring,
      Real.sin_nat_mul_pi, zero_pow (by decide : 2 ≠ 0)]
  · rename_i hl
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hl
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
      show π / 2 * (2 * (k : ℝ) + 1) = k * π + π / 2 by ring,
      Real.sin_add, Real.cos_pi_div_two, mul_zero, zero_add, Real.sin_pi_div_two,
      mul_one, Real.cos_nat_mul_pi, ← pow_mul, mul_comm k, pow_mul]
    simp

theorem spectrum_even (he : Even n) (hG : 0 ≤ G) (hH : G ≤ H n ω 1)
    (heven : ∀ l ∈ Icc 2 (n / 2), Even l → H n ω l ≤ 0)
    (hodd : ∀ l ∈ Icc 3 (n / 2), Odd l → H n ω l ≤ H n ω 1 - G) :
    Spectrum n ω G := by
  refine ⟨hG, hH, fun l hl ↦ ?_⟩
  rw [Q_even_order he]
  split
  · rename_i ha
    rw [mul_zero]
    exact heven _ hl ha
  · rename_i ha
    rw [mul_one]
    have hb := Nat.not_even_iff_odd.mp ha
    have := Nat.odd_iff.mp hb
    have := mem_Icc.mp hl
    exact hodd l (mem_Icc.mpr ⟨by omega, by omega⟩) hb

/-- Fraction of the entropy retained at the first layer in the even comparison. -/
def firstRetained (j : ℕ) : ℝ := if j = 1 then 0.33 else 0

variable {r : ℕ} {c β p : ℕ → ℝ} {z : Fin n → ℂ}

/-- The strengthened logarithmic estimate before conversion to a rotation deficit. -/
theorem even_bound (hn : 4 ≤ n) (he : Even n)
    (h : Prices n r c β p firstRetained)
    (hs : Spectrum n (shortWeight n r c) (0.28 * n / 2))
    (ho : BoundaryOrder z) (hf : Feasible z) (hz : Function.Injective z)
    (hb : ‖hat (cyclic z) (-1)‖ ^ 2 ≤ 0.81 * (1 - ‖hat (cyclic z) 1‖ ^ 2)) :
    Real.log (Δ z) - Real.log ((n : ℝ) ^ n) ≤
      2 * (∑ j ∈ layers n, shortWeight n r c j) * Y z 1 1 -
      0.66 * V z 1 1 - 0.052 * ((n : ℝ) ^ 2 / 2 * (1 - ‖hat (cyclic z) 1‖ ^ 2)) := by
  have hm : 2 ≤ 2 * 1 * Real.sin (angle n (n / 2)) := by
    rw [mul_one]
    exact (regularDiameter_even (NeZero.pos n) he).ge
  have ht : ∑ j ∈ layers n, weight n j * firstRetained j * V z 1 j =
      0.33 * V z 1 1 := by
    rw [sum_eq_single_of_mem 1 (mem_layers.mpr ⟨by decide, by omega⟩)]
    · have hw : weight n 1 = 1 := ite_eq_right (by omega)
      simp [hw, firstRetained]
    · intro j _ hj
      simp [firstRetained, hj]
  have h₁ := h.bound hs (by omega) ho hf hz le_rfl hm
  rw [ht, one_pow, div_one] at h₁
  have h₂ : 0 ≤ 1 - ‖hat (cyclic z) 1‖ ^ 2 := by
    linarith only [hb, sq_nonneg ‖hat (cyclic z) (-1)‖]
  have h₃ := log_Δ_eq_layers hz zero_lt_one
  rw [one_pow, one_mul] at h₃
  rw [h₃]
  change 2 * (∑ j ∈ layers n, weight n j * ∑ i, Real.log (X z 1 j i)) ≤ _
  linarith only [h₁, mul_le_mul_of_nonneg_left hb (sq_nonneg (n : ℝ)),
    mul_nonneg (sq_nonneg (n : ℝ)) h₂]

end Erdos1045.OddCase
