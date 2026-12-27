module

public import Diameter.GraphConstantsTests
public import Diameter.BoxFourier
public import Diameter.PerimeterFlow
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildAfterWordDirect

/-!
# From fixed-point bounds on the half grid to full-grid box inequalities
-/

@[expose] public section

namespace Erdos1045.Cone.BoxTest

open Finset RegularGrid Real Perimeter

variable {n : ℕ} [NeZero n]

theorem D_pos : 0 < (D : ℝ) := by norm_num [D]

theorem piLo_le : (piLo : ℝ) / 10^20 ≤ π := by
  refine le_trans ?_ pi_gt_d20.le
  norm_num [piLo]

omit [NeZero n] in
theorem odd_gamma (he : Even n) {j : ℕ} (hj : Odd j) : Box.gamma n j = Spectral.g n j := by
  obtain ⟨m,hm⟩ := he
  rw [hm,← two_mul]
  exact Box.gamma_eq_g hj

theorem upperG_spec (he : Even n) (hg : ∀ h ∈ layers n,
    |(D : ℝ) * Spectral.g n h - (G n h : ℝ)| ≤ 1) {j : ℕ} (hj : j < n) :
    (D : ℝ) * Box.gamma n j ≤ (upperG n j : ℝ) := by
  by_cases ho : Odd j
  · have hm : j % 2 = 1 := by obtain ⟨r,hr⟩ := ho; omega
    have hmem : min j (n-j) ∈ layers n := mem_layers.mpr ⟨by omega,by omega⟩
    have h := (abs_le.mp (hg _ hmem)).2
    have hr : Spectral.g n (min j (n-j)) = Spectral.g n j := by
      rcases le_total j (n-j) with h | h
      · rw [min_eq_left h]
      rw [min_eq_right h,Spectral.g_reflect hj.le]
    rw [hr] at h
    have hle : (G n (min j (n-j)) : ℝ) ≤ ((G n (min j (n-j))).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    rw [odd_gamma he ho,upperG,ite_eq_left hm,Nat.cast_add,Nat.cast_one]
    linarith only [h,hle]
  have ha : ¬ Box.active n j := fun h => ho h.1
  rw [Box.gamma,ite_eq_right ha,mul_zero]
  positivity

theorem upperS_spec (hs : ∀ h ≤ n/2, sin (angle n h) * D ≤ (S n h : ℝ) + 2)
    {j : ℕ} (hj : j < n) :
    (D : ℝ) * Spectral.sine n j ≤ (upperS n j : ℝ) := by
  have he : Spectral.sine n j = Spectral.sine n (min j (n-j)) := by
    rcases le_total j (n-j) with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h,Spectral.sine_reflect hj.le]
  rw [he,upperS,Nat.cast_add,Nat.cast_ofNat,mul_comm]
  exact hs _ (by omega)

theorem sum_gamma_le (he : Even n) (hg : ∀ h ∈ layers n,
    |(D : ℝ) * Spectral.g n h - (G n h : ℝ)| ≤ 1) :
    D * (∑ k : ZMod n, Box.gamma n k.val) ≤ (totalG n n : ℝ) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv,totalG_eq,← Fin.sum_univ_eq_sum_range,
    Nat.cast_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  change _ * Box.gamma n (ZMod.finEquiv n i).val ≤ _
  rw [Box.toZ_val]
  exact upperG_spec he hg i.isLt

theorem first (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n)
    (hg : ∀ h ∈ layers n, |(D : ℝ) * Spectral.g n h - (G n h : ℝ)| ≤ 1) :
    2 * (∑ k : ZMod n, Box.gamma n k.val) ≤ π^2 * constants1 n := by
  have h₁ := sum_gamma_le he hg
  have h₂ : 2 * (totalG n n : ℝ) * 10^40 ≤ (piLo : ℝ)^2 * (constant1Ticks n : ℝ) := by
    exact_mod_cast (table_spec hn hu he).1
  have h₃ : 2 * (totalG n n : ℝ) ≤ ((piLo:ℝ) / 10^20)^2 * constant1Ticks n := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    convert h₂ using 1
    norm_num
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) piLo_le 2)
    (by positivity : (0:ℝ) ≤ constant1Ticks n)
  rw [constants1_eq]
  apply le_of_mul_le_mul_left _ D_pos
  rw [show (D:ℝ) * (π ^ 2 * (constant1Ticks n / (10:ℝ)^24)) = π^2 * constant1Ticks n by
    rw [D,Nat.cast_pow,Nat.cast_ofNat]; ring]
  linarith only [h₁,h₃,h₄]

theorem second (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n)
    (hg : ∀ h ∈ layers n, |(D : ℝ) * Spectral.g n h - (G n h : ℝ)| ≤ 1)
    (hs : ∀ h ≤ n/2, sin (angle n h) * D ≤ (S n h : ℝ) + 2) (k : ZMod n) :
    4 * (n:ℝ)^3 * Spectral.sine n k.val ^ 2 * Box.gamma n k.val ≤
      constants2 n * ((k.val:ℝ) * (n-(k.val:ℝ))) := by
  have hk := k.val_lt
  have hc : 4 * (n:ℝ)^3 * (upperS n k.val : ℝ)^2 * upperG n k.val ≤
      (constant2Ticks n : ℝ) * (k.val * ((n-k.val : ℕ) : ℝ)) * (D:ℝ)^2 := by
    exact_mod_cast (table_spec hn hu he).2 k.val hk
  rw [Nat.cast_sub hk.le] at hc
  have hg' := upperG_spec he hg hk
  have hs' := upperS_spec hs hk
  have hsn : 0 ≤ Spectral.sine n k.val := by
    by_cases hz : k.val = 0
    · simp [hz,Spectral.sine]
    exact (Spectral.sine_pos (by omega) hk).le
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg D_pos.le hsn) hs' 2)
      (by positivity : (0:ℝ) ≤ 4 * n^3)) hg'
    (mul_nonneg D_pos.le (Box.gamma_nonneg _ _)) (by positivity)
  have hd := D_pos
  have hd' : constants2 n * D = (constant2Ticks n : ℝ) := by
    rw [constants2_eq,D,Nat.cast_pow,Nat.cast_ofNat,div_mul_cancel₀ _ (by positivity)]
  rw [← hd'] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ)^3 by positivity)
  linarith only [h,hc]

end Erdos1045.Cone.BoxTest
