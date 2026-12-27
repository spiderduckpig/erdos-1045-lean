module

public import Diameter.ConeDualVerified
public import Diameter.ConeRadius
public import Diameter.OddBridgePrice
import Diameter.BuildGroup0361

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

theorem Scalar.chord {x i e t R H : ℝ} (h : Scalar x i e t R H) {c : ℂ}
    (hr : 0 < ‖c‖) (hR : ‖c‖ ≤ R) (ha : 1 - cos c.arg ≤ H) :
    0 ≤ x * (c.re - 1)^2 + i * c.im^2 + e * (‖c‖ - c.re) + t * phi ‖c‖ := by
  have hq := h _ _ hr hR (sub_nonneg.mpr (cos_le_one _)) ha
  have he : ‖c‖ ^ 2 * (1 - cos c.arg) * (2 - (1 - cos c.arg)) = c.im ^ 2 := by
    rw [← Complex.norm_mul_sin_arg c, mul_pow]
    linear_combination -‖c‖^2 * Real.sin_sq_add_cos_sq c.arg
  have he' : ‖c‖^2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq c.re, sq c.im]
  rw [mul_assoc (i-x), mul_assoc (i-x),
    he, mul_assoc (e+2*x), mul_sub ‖c‖, mul_one, Complex.norm_mul_cos_arg] at hq
  linarith only [hq, congrArg (x * ·) he']

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ} {priorU : ℕ}

theorem Scalar.layer {x i e t R H : ℝ} (h : Scalar x i e t R H)
    (hi : Function.Injective z) (hk : k ∈ layers n) (hr : ∀ j, ‖ratio z k j‖ ≤ R)
    (ha : ∀ j, 1 - cos (ratio z k j).arg ≤ H) :
    0 ≤ x * realPart z k + i * imagPart z k + e * angular z k + t * V z 1 k := by
  rw [entropy_eq z hk, realPart, imagPart, angular, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_nonneg fun j _ => h.chord (ratio_pos hi hk j) (hr j) (ha j)

namespace Dual

theorem capRadius_bound (hf : Feasible z) (hi : Function.Injective z)
    (hu : priorU ≠ 0 → V z 1 1 ≤ (priorU:ℝ)/10000) (hk : k ∈ layers n) (i : Fin n) :
    ‖ratio z k i‖ ≤ capRadius n k priorU := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hs := sin_angle_pos hk₀ hk₁
  have h₁ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have h₂ : ‖ratio z k i‖ ≤ 1 / sin (angle n k) := by
    rw [le_div_iff₀ hs, norm_ratio z hk]
    exact OddCase.X_mul_sin_le hf (le_refl 1) hk i
  unfold capRadius
  dsimp only
  split
  · exact h₂
  rename_i h
  refine le_min h₂ ((le_div_iff₀ hs).mpr ?_)
  have ht := length_bound z i (by omega : k ≤ n)
    (mul_pos two_pos (sin_angle_pos (mem_layers.mp h₁).1 (mem_layers.mp h₁).2))
    (regular_gap h₁) (ratio_pos hi h₁) ((entropy_eq z h₁).symm.le.trans (hu h))
  rw [norm_displacement z hk, mul_right_comm 2 ((priorU:ℝ)/10000)] at ht
  linarith only [ht]

omit [NeZero n] in
theorem capHeight_bound {B : ℕ} {c : ℂ} (hb : B ≤ 314)
    (ha : 0 < B → |c.arg| ≤ (B : ℝ) / 100) :
    1 - cos c.arg ≤ capHeight B := by
  unfold capHeight
  split
  · linarith only [neg_one_le_cos c.arg]
  · rename_i h
    have hb' : (B : ℝ) ≤ 314 := by exact_mod_cast hb
    have hπ : (B : ℝ) / 100 ≤ π := by linarith [pi_gt_d2]
    have ht := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg c.arg) hπ (ha (by omega))
    rw [cos_abs] at ht
    exact sub_le_sub_left ht _

def layerTerm (w : Dual) (z : Fin n → ℂ) (M : ℕ → ℝ) (b : Bool) (k : ℕ) : ℝ :=
  w.x n k * realPart z k + w.i n k * imagPart z k + w.e n k * angular z k +
    w.t n k M b * V z 1 k

theorem Verified.layers_nonneg {w : DualInput} {D₀ μ B C₁ C₂ target : ℝ}
    {M : ℕ → ℝ} {ang : ℕ → ℕ} {b : Bool}
    (hc : Verified n w D₀ μ B C₁ C₂ target priorU M ang b)
    (hf : Feasible z) (hi : Function.Injective z)
    (hu : priorU ≠ 0 → V z 1 1 ≤ (priorU:ℝ)/10000)
    (ha : ∀ k ∈ layers n, 0 < ang k → ∀ i, |(ratio z k i).arg| ≤ (ang k:ℝ)/100) :
    0 ≤ (n:ℝ)/2 * ∑ k ∈ layers n, w.real.layerTerm z M b k :=
  mul_nonneg (by positivity) (sum_nonneg fun k hk =>
    (hc.scalar k hk).layer hi hk (capRadius_bound hf hi hu hk)
      (fun j => capHeight_bound (hc.angles k hk) fun h => ha k hk h j))

end Dual

end Erdos1045.Cone
