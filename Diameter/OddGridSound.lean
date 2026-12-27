module

public import Diameter.Defs
public import Diameter.FourierBridge
public import Diameter.OddGridBounds
public import Diameter.RegularPrice

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase.Grid

open Finset Perimeter Spectral Real

variable {n w k : ℕ} [NeZero n]

theorem denom_pos (n : ℕ) [NeZero n] : 0 < (denom n : ℝ) := by
  have := NeZero.pos n
  unfold denom
  positivity

theorem coeff_eq (n : ℕ) [NeZero n] : coeff n = bridgeC n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold coeff numer denom bridgeC
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem capacity_scaled (hc : capacity n w k) :
    1 + coeff n * ((su w k : ℝ) / D) ^ 2 +
      ((su w k : ℝ) / D) ^ 2 * ((U n w k : ℝ) / (D : ℝ) ^ 3) ≤
    beta w k * ((sl w k : ℝ) / D) * ((Z w k : ℝ) / (D : ℝ) ^ 2) / 2 := by
  have hD := D_pos_real
  have hd := denom_pos n
  have h := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at h
  unfold coeff beta
  field_simp
  linarith only [h]

theorem cost_scaled (hc : cost n w k) :
    ((su w k : ℝ) / D) ^ 2 * ((T n w k : ℝ) / (D : ℝ) ^ 4) +
      coeff n * ((su w k : ℝ) / D) * (2 + (su w k : ℝ) / D) / 3 <
      (limit n k : ℝ) / 100 := by
  have hD := D_pos_real
  have hd := denom_pos n
  have h := Nat.cast_lt (α := ℝ) |>.mpr hc
  push_cast at h
  unfold coeff
  field_simp
  linarith only [h]

theorem capacity_sound (h : ∀ i ∈ Icc 1 (n/4), Bounds n w i)
    (hk : k ∈ Icc 2 (n/4)) (hc : capacity n w k) :
    shortWeight n (n/4) (fun _ ↦ bridgeC n) k +
      sin (angle n k) ^ 2 * prefixU n (n/4) (beta w) k ≤
      beta w k * sin (angle n k) * splitZ n k / 2 := by
  have hk' := mem_Icc.mp hk
  have ha := h k (mem_Icc.mpr ⟨by omega, hk'.2⟩)
  have hsq := pow_le_pow_left₀ ha.sin_nonneg ha.upper 2
  rw [shortWeight, ite_eq_left hk'.2, ← coeff_eq n]
  refine le_trans ?_ ((capacity_scaled hc).trans ?_)
  · refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (coeff_nonneg n))) ?_
    exact (mul_le_mul_of_nonneg_left (U_upper h k) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsq (by positivity))
  · exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left ha.lower (beta_nonneg w k))
        (Z_lower h hk'.2) (by positivity)
        (mul_nonneg (beta_nonneg w k) ha.sin_nonneg)) zero_le_two

theorem cost_sound (h : ∀ i ∈ Icc 1 (n/4), Bounds n w i)
    (hk : k ∈ Icc 1 (n/4)) (hc : cost n w k) :
    prefixCost n (n/4) (beta w) (price n) k +
      shortCharge n (n/4) (fun _ ↦ bridgeC n) k < (limit n k : ℝ) / 100 := by
  have ha := h k hk
  rw [prefixCost, shortCharge, ite_eq_left (mem_Icc.mp hk).2, ← coeff_eq n]
  refine lt_of_le_of_lt (add_le_add ?_ ?_) (cost_scaled hc)
  · exact (mul_le_mul_of_nonneg_left (T_upper h k) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.sin_nonneg ha.upper 2) (by positivity))
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha.upper (coeff_nonneg n))
      (add_le_add le_rfl ha.upper) (add_nonneg zero_le_two ha.sin_nonneg)
      (mul_nonneg (coeff_nonneg n) (by positivity))

/-- Every accepted integer witness yields the exact real prefix and
the required strict costs on the whole short interval. -/
theorem sound (h : check n w = true) :
    Prefix n (n/4) (shortWeight n (n/4) (fun _ ↦ bridgeC n)) (beta w) (price n) ∧
    ∀ j ∈ Icc 1 (n/4), prefixCost n (n/4) (beta w) (price n) j +
      shortCharge n (n/4) (fun _ ↦ bridgeC n) j < (limit n j : ℝ) / 100 := by
  obtain ⟨ha, hc, hp⟩ := check_spec h
  refine ⟨⟨?_, fun k _ ↦ beta_nonneg w k, ?_, fun k hk ↦ capacity_sound ha hk (hc k hk)⟩,
    fun j hj ↦ cost_sound ha hj (hp j hj)⟩
  · intro j hj
    rw [shortWeight, ite_eq_left (mem_Icc.mp hj).2, ← coeff_eq n]
    exact add_nonneg zero_le_one (mul_nonneg (coeff_nonneg n) (sq_nonneg _))
  · intro l hl
    have := mem_Ico.mp hl
    have h' := priceNum_spec (n := n) (l := l) (by omega) (by omega)
    simpa only [price, quoteNum, D, Nat.cast_pow, Nat.cast_ofNat] using h'

end Erdos1045.OddCase.Grid
