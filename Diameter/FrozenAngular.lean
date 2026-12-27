module

public import Diameter.Defs
public import Diameter.FrozenFrame

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

variable {S D τ t R I : ℝ}

theorem root_bounds (hS : 0 ≤ S) (hD : D ≤ 0.509 * S ^ 2) :
    √D ≤ 0.714 * S ∧ √(D / 2) ≤ 0.505 * S := by
  constructor <;> apply Real.sqrt_le_iff.mpr <;>
    exact ⟨by positivity, by linarith only [hD, sq_nonneg S]⟩

/-- Squaring the real-part lower bound, including the mixed loss term. -/
theorem real_lower (hS : 0 ≤ S) (hD : 0 ≤ D) (hD' : D ≤ 0.509 * S ^ 2)
    (hτ : 0 ≤ τ) (ht : τ ≤ t) (hR : 0 ≤ R)
    (h : √(Real.cos τ ^ 2 * S ^ 2 - D / 2) - τ * √D / 2 ≤ √R) :
    (1 - t ^ 2) * S ^ 2 - D / 2 - t * 0.714 * S ^ 2 ≤ R := by
  let a := √(Real.cos τ ^ 2 * S ^ 2 - D / 2)
  have ha : 0 ≤ a := sqrt_nonneg _
  have ha' : a ≤ S := by
    refine Real.sqrt_le_iff.mpr ⟨hS, ?_⟩
    have hh : Real.cos τ ^ 2 ≤ 1 := by
      linarith only [Real.sin_sq_add_cos_sq τ, sq_nonneg (Real.sin τ)]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg S), hD]
  have hc : 1 - t ^ 2 ≤ Real.cos τ ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq τ, Real.sin_sq_le_sq (x := τ),
      pow_le_pow_left₀ hτ ht 2]
  have hl : (1 - t ^ 2) * S ^ 2 - D / 2 ≤ a ^ 2 := by
    unfold a
    rw [Real.sq_sqrt']
    apply le_max_of_le_left
    exact sub_le_sub (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) le_rfl
  have hd : a - √R ≤ τ * √D / 2 := by
    change a - τ * √D / 2 ≤ √R at h
    linarith
  have hr := (root_bounds hS hD').1
  have ht₀ := hτ.trans ht
  have hu : 2 * a * (a - √R) ≤ 2 * S * (t * (0.714 * S) / 2) :=
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * a)).trans (by gcongr)
  linarith only [hl, hu, sq_nonneg (a - √R), Real.sq_sqrt hR]

theorem imag_upper (hS : 0 ≤ S) (hD : 0 ≤ D) (hD' : D ≤ 0.509 * S ^ 2)
    (hτ : 0 ≤ τ) (ht : τ ≤ t) (hI : 0 ≤ I) (h : √I ≤ √(D / 2) + τ * S) :
    I ≤ D / 2 + t ^ 2 * S ^ 2 + 2 * t * 0.505 * S ^ 2 := by
  have h₁ := pow_le_pow_left₀ (sqrt_nonneg _) (h.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hS))) 2
  have h₂ := (root_bounds hS hD').2
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (hτ.trans ht) hS)
  linarith only [h₁, h₃, Real.sq_sqrt hI, Real.sq_sqrt (div_nonneg hD (by norm_num : (0 : ℝ) ≤ 2))]

namespace Row

variable {r : Row}

theorem Valid.nonneg_t (hr : r.Valid) : 0 ≤ r.t := by
  have h := hr.s₀
  unfold t
  positivity

theorem Valid.denom (hr : r.Valid) : 0 < 1 - r.x ^ 2 := by
  nlinarith only [hr.x₀, hr.x₁]

/-- Combining the angular and free-direction quadratic losses. -/
theorem Valid.coercive (hr : r.Valid) {a : State} {M U V : ℝ}
    (hS : 0 ≤ a.S) (hD : 0 ≤ D) (hD' : D ≤ 0.509 * a.S ^ 2)
    (hτ : 0 ≤ τ) (ht : τ ≤ r.t) (hR : 0 ≤ R) (hI : 0 ≤ I)
    (h₁ : √(Real.cos τ ^ 2 * a.S ^ 2 - D / 2) - τ * √D / 2 ≤ √R)
    (h₂ : √I ≤ √(D / 2) + τ * a.S)
    (h₃ : M ≤ -(1 - 1 / 128) * (1 - τ ^ 2 / 12) * D)
    (h₄ : U = a.W ^ 2 + V) (h₅ : V ≤ 0.26 * a.W ^ 2) :
    M - r.ell * (R + U) + r.kap * (I + V) ≤ -r.A * a.S ^ 2 - r.B * a.W ^ 2 := by
  have hz := real_lower hS hD hD' hτ ht hR h₁
  have hi := imag_upper hS hD hD' hτ ht hI h₂
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ ht 2) hD
  have hm := mul_le_mul_of_nonpos_left hD' hr.sign
  rw [h₄]
  unfold A B
  unfold corr at hm ⊢
  linarith only [h₃, hb, hm, mul_le_mul_of_nonneg_left hz hr.pos.le,
    mul_le_mul_of_nonneg_left hi (hr.pos.le.trans hr.kap_ge),
    mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hr.kap_ge)]

end Row

end Erdos1045.Frozen
