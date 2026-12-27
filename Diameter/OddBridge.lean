module

public import Diameter.Defs
public import Diameter.OddBridgePrice
public import Diameter.RegularBridge

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Perimeter OddCase
open scoped Real

namespace OddCase

variable {n r : ℕ} {c β p d : ℕ → ℝ} {z : Fin n → ℂ}

/-- A certificate using only the short layers and the residual spectrum. -/
def ShortCertified (n : ℕ) : Prop :=
  ∃ (r : ℕ) (c β p : ℕ → ℝ), r ≤ n / 4 ∧
    (∀ j ∈ Icc 1 r, 0 ≤ c j) ∧
    Prefix n r (shortWeight n r c) β p ∧
    (∀ j ∈ Icc 1 r, prefixCost n r β p j + shortCharge n r c j < 1) ∧
    Spectrum n (shortWeight n r c) 0

theorem ShortCertified.prices (h : ShortCertified n) :
    ∃ r c β p d, Prices n r c β p d ∧ (∀ j ∈ layers n, 0 < d j) ∧
      Spectrum n (shortWeight n r c) 0 := by
  obtain ⟨r, c, β, p, hr, hc, ht, hp, hs⟩ := h
  let d (j : ℕ) := if j ∈ Icc 1 r then
    min 1 (1 - (prefixCost n r β p j + shortCharge n r c j)) else 1
  refine ⟨r, c, β, p, d, ⟨hr, hc, ht, ?_, ?_⟩, ?_, hs⟩
  · intro j hj
    unfold d
    rw [ite_eq_left hj]
    exact le_sub_comm.mpr (min_le_right _ _)
  · intro j _
    unfold d
    split
    · exact min_le_left _ _
    · exact le_rfl
  · intro j _
    unfold d
    split
    · rename_i hj
      exact lt_min zero_lt_one (sub_pos.mpr (hp j hj))
    · exact zero_lt_one

variable [NeZero n]

theorem Y_one_nonpos (hn : 2 ≤ n) (ho : BoundaryOrder z) (hf : Feasible z) :
    Y z (Real.cos (π / (2 * n)))⁻¹ 1 ≤ 0 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs := sin_pi_div_pos hn
  have hc := regular_cos_pos hn
  rw [Y_one_eq, sub_nonpos, div_le_iff₀ (by positivity)]
  have h := sideRadius_le hn ho hf
  rw [sideRadius, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

theorem Prices.odd (h : Prices n r c β p d) (hs : Spectrum n (shortWeight n r c) 0)
    (hn : 2 ≤ n) (hodd : Odd n) (ho : BoundaryOrder z)
    (hz : Function.Injective z) (hf : Feasible z) :
    (∑ j ∈ layers n, weight n j * ∑ i, Real.log (X z (Real.cos (π / (2 * n)))⁻¹ j i)) ≤
      -∑ j ∈ layers n, weight n j * d j * V z (Real.cos (π / (2 * n)))⁻¹ j := by
  have hc := regular_cos_pos hn
  have hR := one_le_inv₀ hc |>.mpr (Real.cos_le_one _)
  have hm : 2 ≤ 2 * (Real.cos (π / (2 * n)))⁻¹ * Real.sin (angle n (n / 2)) := by
    have he := regularDiameter_odd hodd
    change 2 * Real.sin (angle n (n / 2)) = _ at he
    rw [mul_right_comm, he, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  have hw : 0 ≤ ∑ j ∈ layers n, shortWeight n r c j := by
    refine sum_nonneg fun j hj ↦ ?_
    by_cases hj' : j ≤ r
    · exact h.transfer.weight_nonneg _ (mem_Icc.mpr ⟨(mem_layers.mp hj).1, hj'⟩)
    · rw [shortWeight, ite_eq_right hj']
  have h₁ := h.bound hs hn ho hf hz hR hm
  rw [neg_zero, zero_mul, add_zero, mul_assoc] at h₁
  linarith only [h₁, mul_nonpos_of_nonneg_of_nonpos hw (Y_one_nonpos hn ho hf)]

end OddCase

theorem optimal_iff_oddRegular_of_short {n : ℕ} {z : Fin n → ℂ}
    (hn : 3 ≤ n) (hodd : Odd n) (h : 13 ≤ n → ShortCertified n) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  let : NeZero n := ⟨by omega⟩
  apply optimal_iff_oddRegular_of_fixed_entropy hn hodd
  intro h₁₃ w ho hz hf
  obtain ⟨r, c, β, p, d, hp, hd, hs⟩ := (h h₁₃).prices
  have hn' : 2 ≤ n := by omega
  exact exists_entropy_margin hn' hz (inv_pos.mpr (regular_cos_pos hn'))
    (fun k hk ↦ mul_pos (weight_pos n k) (hd k hk)) (hp.odd hs hn' hodd ho hz hf)

theorem erdos_1045.variants.odd_of_short (n : ℕ) (hn : 3 ≤ n)
    (hodd : Odd n) (h : 13 ≤ n → ShortCertified n) :
    M n = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n :=
  odd_value_of_classification hn fun _ ↦ optimal_iff_oddRegular_of_short hn hodd h

end Erdos1045
