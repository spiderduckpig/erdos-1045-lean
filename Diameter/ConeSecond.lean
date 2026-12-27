module

public import Diameter.ConeUpper
public import Diameter.ConeKernel

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem edge_loss (hn : 128 ≤ n) (hH : edgeAngle z ≤ 1.985) :
    angular z 1 ≤ 0.016 := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  rw [edgeAngle] at hH
  linarith only [hH, mul_le_mul_of_nonneg_right hn' (angular_nonneg z 1)]

theorem deviation_formula (a : ℂ) :
    ‖a - 1‖^2 = (‖a‖-1)^2 + 2 * (‖a‖ - a.re) := by
  have he := Complex.sq_norm a
  rw [Complex.normSq_apply] at he
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  linarith only [he]

theorem deviation_bound {x : ℝ} (hx : 0 < x) (hR : x ≤ 1.8) :
    (x - 1)^2 ≤ 3.1 * phi x := by
  linarith only [sq_deviation_le hx hR, phi_nonneg hx]

theorem edge_energy (hn : 128 ≤ n) (hi : Function.Injective z)
    (hH : edgeAngle z ≤ 1.985) (hu : V z 1 1 ≤ 0.20) :
    ∑ i, ‖ratio z 1 i - 1‖^2 ≤ 0.652 := by
  have h₁ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hd := sum_le_sum (s := univ) fun i _ =>
    deviation_bound (ratio_pos hi h₁ i) (edge_radius (by omega) hi hu i).2.le
  rw [← Finset.mul_sum, ← entropy_eq z h₁] at hd
  simp only [deviation_formula, sum_add_distrib, ← Finset.mul_sum]
  have ha := edge_loss hn hH
  unfold angular at ha
  linarith only [hd, ha, hu]

private theorem second_identity (hn : 128 ≤ n) (z : Fin n → ℂ) (i : Fin n) :
    (1 + regular n 1) * ratio z 2 i =
      ratio z 1 i + regular n 1 * ratio z 1 (i+1) := by
  have h₁ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have h₂ : 2 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have he (w : Fin n → ℂ) :
      displacement w 2 i = displacement w 1 i + displacement w 1 (i+1) := by
    simp only [displacement, Nat.cast_ofNat, Nat.cast_one, show (2:Fin n) = 1+1 by norm_num,
      ← add_assoc]
    abel
  have hw : displacement (regular n) 1 i * regular n 1 = displacement (regular n) 1 (i+1) := by
    simp only [displacement, Nat.cast_one, sub_mul, ← regular_add]
  have hr : displacement (regular n) 1 i * (1 + regular n 1) = displacement (regular n) 2 i := by
    rw [mul_add, mul_one, hw, he]
  apply mul_left_cancel₀ (regular_gap_ne h₁ i)
  rw [mul_add, ← mul_assoc, hr, ← mul_assoc (displacement _ _ _) (regular n 1), hw,
    ratio, ratio, ratio, chord, chord, chord, mul_div_cancel₀ _ (regular_gap_ne h₂ i),
    mul_div_cancel₀ _ (regular_gap_ne h₁ i), mul_div_cancel₀ _ (regular_gap_ne h₁ (i+1)), he]

private theorem rotation_loss {w c : ℂ} (hw : ‖w‖ = 1) (hd : ‖w-1‖ ≤ 0.05)
    (hr : 0 < ‖c‖) (hr' : ‖c‖ ≤ 1.8) (hc : ‖c‖ - c.re ≤ 0.016) :
    c.re - 0.015 ≤ (w*c).re := by
  have he := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hd
  rw [deviation_formula, hw] at he
  have ha : 1 - w.re ≤ 0.00125 := by linarith only [he]
  have hb : |w.im| ≤ 0.05 := by
    simpa using (Complex.abs_im_le_norm (w-1)).trans hd
  have hi : |c.im| ≤ 0.24 := by
    have hc' := (div_le_iff₀ hr).mp (im_cost hr)
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [hc', hr', mul_le_mul_of_nonneg_right hc hr.le]
  have hx : (1 - w.re) * c.re ≤ 0.00125 * 1.8 :=
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm c).trans hr')
      (sub_nonneg.mpr ((Complex.re_le_norm w).trans hw.le)) |>.trans
      (mul_le_mul_of_nonneg_right ha (by norm_num))
  have hy : w.im * c.im ≤ 0.05 * 0.24 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hb hi (abs_nonneg _) (by norm_num))
  rw [Complex.mul_re]
  linarith only [hx, hy]

theorem radius_second (hn : 128 ≤ n) (hi : Function.Injective z)
    (hH : edgeAngle z ≤ 1.985) (hu : V z 1 1 ≤ 0.20) (i : Fin n) :
    0.47 ≤ ‖ratio z 2 i‖ := by
  have h₁ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hd : ‖regular n 1 - 1‖ ≤ 0.05 := by
    have hw := regular_gap h₁ 0
    rw [displacement, zero_add, regular_zero, Nat.cast_one] at hw
    have ha : angle n 1 ≤ 0.025 := by simpa using angle_small hn 1
    linarith only [hw, ha, sin_le (angle_pos (n := n) (by decide : 0 < 1)).le]
  have hne : i ≠ i+1 := by
    intro he
    have h := regular_gap_ne h₁ i
    rw [displacement, Nat.cast_one, ← he, sub_self] at h
    exact h rfl
  have hl (j : Fin n) : 0 ≤ ‖ratio z 1 j‖ - (ratio z 1 j).re :=
    sub_nonneg.mpr (Complex.re_le_norm _)
  have hp := (pair_le_sum hl hne).trans (edge_loss hn hH)
  have hc := edge_radius (by omega) hi hu
  have ht := rotation_loss (norm_regular _) hd (ratio_pos hi h₁ (i+1)) (hc (i+1)).2.le
    (by linarith only [hp, hl i])
  have hm : (ratio z 1 i + regular n 1 * ratio z 1 (i+1)).re ≤ 2 * ‖ratio z 2 i‖ := by
    rw [← second_identity hn z i]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_one, norm_regular, one_add_one_eq_two] using norm_add_le (1:ℂ) (regular n 1)
  rw [Complex.add_re] at hm
  linarith only [hm, ht, hp, (hc i).1, (hc (i+1)).1]

end Erdos1045.Cone
