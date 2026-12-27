module

public import Diameter.Defs
public import Diameter.OddProduct
public import Diameter.OddVariation
public import Diameter.RegularBounds

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter
open scoped Real Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R S : ℝ}

theorem sideRadius_le (hn : 2 ≤ n) (ho : BoundaryOrder z) (hf : Feasible z) :
    sideRadius z ≤ (Real.cos (π / (2 * n)))⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs := sin_pi_div_pos hn
  have hc := regular_cos_pos hn
  rw [sideRadius, div_le_iff₀ (by positivity)]
  refine (perimeter_le ho hf).trans_eq ?_
  have he : Real.sin (π / n) =
      2 * Real.sin (π / (2 * n)) * Real.cos (π / (2 * n)) := by
    rw [← Real.sin_two_mul, show 2 * (π / (2 * n)) = π / n by ring]
  rw [he, inv_mul_eq_div, eq_div_iff hc.ne']
  ring

theorem log_X_antitone (hz : Function.Injective z) (hR : 0 < R) (hrs : R ≤ S)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ n / 2) (i : Fin n) :
    Real.log (X z S k i) ≤ Real.log (X z R k i) := by
  apply Real.log_le_log (X_pos hz (hR.trans_le hrs) hk hk' i)
  have hs := sin_angle_pos hk hk'
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs zero_le_two) hs.le)

theorem log_X_first_le (hn : 2 ≤ n) (hz : Function.Injective z) (hR : 0 < R)
    (hY : Y z R 1 = 0) : (∑ i, Real.log (X z R 1 i)) ≤ 0 := by
  rw [log_sum_eq, hY, zero_sub]
  exact neg_nonpos.mpr (V_nonneg hz hR (by decide) (by omega))

/-- In odd orders, each chord in the last layer of the scaled regular
polygon reaches diameter two. -/
theorem log_X_last_le (hn : 3 ≤ n) (hodd : Odd n) (hz : Function.Injective z)
    (hf : Feasible z) (i : Fin n) :
    Real.log (X z (Real.cos (π / (2 * n)))⁻¹ (n / 2) i) ≤ 0 := by
  have hc := regular_cos_pos (n := n) (by omega)
  apply Real.log_nonpos (X_pos hz (inv_pos.mpr hc) (by omega) le_rfl i).le
  have he : 2 * (Real.cos (π / (2 * n)))⁻¹ * Real.sin (angle n (n/2)) = 2 := by
    have h := regularDiameter_odd hodd
    change 2 * Real.sin (angle n (n/2)) = _ at h
    rw [mul_right_comm, h, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  rw [X, he]
  exact (div_le_one zero_lt_two).mpr (hf _ _)

theorem Δ_le_oddRegular_of_log (hn : 3 ≤ n) (hz : Function.Injective z)
    (hR : 0 < R) (hrs : R ≤ (Real.cos (π / (2 * n)))⁻¹)
    (he : (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i)) ≤ 0) :
    Δ z ≤ Δ (oddRegular n) := by
  have hc := regular_cos_pos (n := n) (by omega)
  apply ((Δ_le_iff hz hR).mpr he).trans
  unfold oddRegular
  rw [Δ_scaled_regular, Complex.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hrs _) (by positivity)

/-- The terminal layer can be removed altogether in odd orders. Earlier
layers are compared at the radius fixed by the actual perimeter. -/
theorem Δ_le_oddRegular_of_prefix (hn : 3 ≤ n) (hodd : Odd n)
    (hz : Function.Injective z) (hf : Feasible z) (hR : 0 < R)
    (hrs : R ≤ (Real.cos (π / (2 * n)))⁻¹)
    (he : (∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z R k i)) ≤ 0) :
    Δ z ≤ Δ (oddRegular n) := by
  have hc := regular_cos_pos (n := n) (by omega)
  apply Δ_le_oddRegular_of_log hn hz (inv_pos.mpr hc) le_rfl
  have hwt (k : ℕ) : weight n k = 1 := by
    have ho := Nat.odd_iff.mp hodd
    exact ite_eq_right (by omega)
  simp_rw [hwt, one_mul]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega : 1 ≤ n / 2)]
  apply add_nonpos
  · refine le_trans ?_ he
    refine sum_le_sum fun k hk => sum_le_sum fun i _ => ?_
    exact log_X_antitone hz hR hrs (mem_Ico.mp hk).1 (mem_Ico.mp hk).2.le i
  · exact sum_nonpos fun i _ => log_X_last_le hn hodd hz hf i

end Erdos1045.OddCase
