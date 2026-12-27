module

public import Diameter.Defs
public import Diameter.RegularLineCore
import Diameter.BuildGroup0378

@[expose] public section

noncomputable section

open Erdos1045.Spectral
open scoped Real

namespace Erdos1045.Frozen

open Tail (mean edgeReal Free)

private theorem mix_below {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha' : a = 0
  · rw [ha', zero_add] at hab
    simpa only [ha', hab, zero_mul, zero_add, one_mul] using hy
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha')))
      (mul_le_mul_of_nonneg_left hy.le hb)).trans_eq (by rw [← add_mul, hab, one_mul])

private theorem line_mix {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) (t L : ℝ) :
    x + t • (L⁻¹ • (y - x)) = (1 - t / L) • x + (t / L) • y := by
  rw [smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul, one_smul]
  abel

theorem segment_bounds {n : ℕ} [NeZero n] {θ θ₂ : Fin n → ℝ}
    {v v₂ : ZMod n → ℂ} {A W : ℝ}
    (ha : aS θ < A) (hw : √(V (edgeReal v)) < W)
    (ha₂ : aS θ₂ < A) (hw₂ : √(V (edgeReal v₂)) < W)
    {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : t ∈ Set.Icc 0 L) :
    aS (θ + t • (L⁻¹ • (θ₂ - θ))) < A ∧
      √(V (edgeReal (v + t • (L⁻¹ • (v₂ - v))))) < W := by
  rw [line_mix, line_mix]
  have hb : 0 ≤ t / L := div_nonneg ht.1 hL.le
  have hc : 0 ≤ 1 - t / L := sub_nonneg.mpr ((div_le_one hL).mpr ht.2)
  have hbc : 1 - t / L + t / L = 1 := sub_add_cancel _ _
  constructor
  · have hx := pow_lt_pow_left₀ ha (aS₀ θ) (by decide : (2 : ℕ) ≠ 0)
    have hy := pow_lt_pow_left₀ ha₂ (aS₀ θ₂) (by decide : (2 : ℕ) ≠ 0)
    have he := (aS_mix_sq hc hb hbc θ θ₂).trans_lt (mix_below hc hb hbc hx hy)
    exact lt_of_not_ge fun h => he.not_ge (pow_le_pow_left₀ ((aS₀ θ).trans ha.le) h 2)
  · have hx := pow_lt_pow_left₀ hw (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    have hy := pow_lt_pow_left₀ hw₂ (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt (V_nonneg _)] at hx hy
    exact (Real.sqrt_lt (V_nonneg _) ((Real.sqrt_nonneg _).trans hw.le)).mpr
      ((V_edgeReal_mix hc hb hbc v v₂).trans_lt (mix_below hc hb hbc hx hy))

/-- Two chart parameters agree up to a common translation, or are joined by a
unit-speed segment inside the same open angular and edge-energy bounds. -/
theorem normalized_line {m : ℕ} [NeZero m] {θ θ₂ : Fin (2 * m) → ℝ}
    {v v₂ : ZMod (2 * m) → ℂ} (hn : 128 ≤ 2 * m)
    (hz : mean θ = 0) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (ha : aS θ < 8 / ((2 * m : ℕ) : ℝ)) (hv : Free v m)
    (hw : √(V (edgeReal v)) < 5 / ((2 * m : ℕ) : ℝ))
    (hz₂ : mean θ₂ = 0) (hp₂ : ∀ i, θ₂ (i + Word.half m) = θ₂ i)
    (ha₂ : aS θ₂ < 8 / ((2 * m : ℕ) : ℝ)) (hv₂ : Free v₂ m)
    (hw₂ : √(V (edgeReal v₂)) < 5 / ((2 * m : ℕ) : ℝ)) :
    (θ = θ₂ ∧ ∃ c : ℂ, ∀ i, v i = v₂ i + c) ∨
    ∃ (L : ℝ) (η : Fin (2 * m) → ℝ) (w : ZMod (2 * m) → ℂ),
      0 < L ∧ θ + L • η = θ₂ ∧ v + L • w = v₂ ∧
      mean η = 0 ∧ (∀ i, η (i + Word.half m) = η i) ∧ Free w m ∧
      aS η ^ 2 + (√(V (edgeReal w))) ^ 2 = 1 ∧
      ∀ t ∈ Set.Icc 0 L, aS (θ + t • η) < 8 / ((2 * m : ℕ) : ℝ) ∧
        √(V (edgeReal (v + t • w))) < 5 / ((2 * m : ℕ) : ℝ) := by
  have hz' : mean (θ₂ - θ) = 0 := by
    change mean (fun i => θ₂ i - θ i) = 0
    rw [Tail.mean_sub, hz₂, hz, sub_zero]
  let L := √(aS (θ₂ - θ) ^ 2 + V (edgeReal (v₂ - v)))
  have hV := V_nonneg (edgeReal (v₂ - v))
  have hL2 : L ^ 2 = aS (θ₂ - θ) ^ 2 + V (edgeReal (v₂ - v)) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) hV)
  rcases (show 0 ≤ L from Real.sqrt_nonneg _).eq_or_lt with hL | hL
  · left
    rw [← hL, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hL2
    have hs : aS (θ₂ - θ) = 0 := by nlinarith only [hL2, hV]
    have he : energy (v₂ - v) ≤ 0 := by
      linarith only [(hv₂.sub hv).mass rfl hn, hL2, sq_nonneg (aS (θ₂ - θ))]
    refine ⟨(sub_eq_zero.mp (eq_zero_of_aS_zero hz' hs)).symm, v 0 - v₂ 0, fun i => ?_⟩
    have hc := constant_of_energy_nonpos _ he i
    simp only [Pi.sub_apply] at hc
    linear_combination -hc
  · right
    refine ⟨L, L⁻¹ • (θ₂ - θ), L⁻¹ • (v₂ - v), hL, ?_, ?_, ?_, ?_,
      (hv₂.sub hv).smul _, ?_, segment_bounds ha hw ha₂ hw₂ hL⟩
    · rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, add_sub_cancel]
    · rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, add_sub_cancel]
    · change mean (fun i => L⁻¹ * (θ₂ - θ) i) = 0
      rw [Tail.mean_mul, hz', mul_zero]
    · intro i
      simp only [Pi.smul_apply, Pi.sub_apply, hp, hp₂]
    · rw [aS_smul_sq, Real.sq_sqrt (V_nonneg _), V_edgeReal_smul, ← mul_add,
        ← hL2, ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]

end Erdos1045.Frozen
