module

public import Diameter.ConePolygon
public import Diameter.ConeAngleTest
public import Diameter.ConeReflected
public import Diameter.WordGauge
public import Diameter.OddProduct
public import Diameter.PerimeterFlow
import Diameter.BuildGroup0062

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter
open scoped ComplexConjugate Fin.NatCast

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- Chord ratio with respect to the fixed regular polygon. -/
def ratio (z : Fin n → ℂ) (k : ℕ) (i : Fin n) := chord z (regular n) k i

def deficit (z : Fin n → ℂ) := alignment z (regular n)

def angular (z : Fin n → ℂ) (k : ℕ) : ℝ :=
  ∑ i, (‖ratio z k i‖ - (ratio z k i).re)

def angularTotal (z : Fin n → ℂ) : ℝ :=
  2 * ∑ k ∈ layers n, weight n k * angular z k

def edgeAngle (z : Fin n → ℂ) : ℝ := n * angular z 1

def totalEntropy (z : Fin n → ℂ) : ℝ :=
  ∑ k ∈ layers n, weight n k * V z 1 k

def logRatio (z : Fin n → ℂ) : ℝ := Real.log (Δ z) - Real.log ((n : ℝ)^n)

theorem regular_gap (hk : k ∈ layers n) (i : Fin n) :
    ‖displacement (regular n) k i‖ = 2 * sin (angle n k) := by
  obtain ⟨_,hk'⟩ := mem_layers.mp hk
  have hn := NeZero.pos n
  rw [displacement, norm_regular_sub, add_sub_cancel_left, Fin.val_cast_of_lt (by omega : k < n)]
  rfl

theorem regular_gap_ne (hk : k ∈ layers n) (i : Fin n) : displacement (regular n) k i ≠ 0 := by
  apply norm_pos_iff.mp
  rw [regular_gap hk]
  exact mul_pos zero_lt_two (sin_angle_pos (mem_layers.mp hk).1 (mem_layers.mp hk).2)

theorem norm_ratio (z : Fin n → ℂ) (hk : k ∈ layers n) (i : Fin n) :
    ‖ratio z k i‖ = X z 1 k i := by
  rw [ratio, chord, norm_div, regular_gap hk, X, mul_one]
  rfl

theorem mean_ratio (z : Fin n → ℂ) (hk : k ∈ layers n) :
    ∑ i, ratio z k i = Word.correlation z := by
  let r := regular n (k : Fin n)
  let f := fun i => z i * conj (regular n i)
  have hr : r - 1 ≠ 0 := by
    have h := regular_gap_ne hk 0
    rw [displacement, zero_add, regular_zero] at h
    exact h
  have hmul (i : Fin n) : regular n i * f i = z i := by
    unfold f
    rw [mul_left_comm, Complex.mul_conj', norm_regular]
    norm_num
  have hs (i : Fin n) :
      ratio z k i * (r - 1) = r * f (i + (k : Fin n)) - f i := by
    have hw : regular n i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_regular]; norm_num)
    apply mul_left_cancel₀ hw
    rw [mul_sub (regular n i) (r * _), hmul, ← mul_assoc (regular n i) r,
      show regular n i * r = regular n (i + (k : Fin n)) from (regular_add _ _).symm, hmul]
    have he : regular n i * (r - 1) = displacement (regular n) k i := by
      rw [displacement, regular_add, mul_sub, mul_one]
    rw [mul_left_comm, he, ratio, chord, div_mul_cancel₀ _ (regular_gap_ne hk i)]
    rfl
  have hv : ∑ i, f (i + (k : Fin n)) = ∑ i, f i :=
    Fintype.sum_equiv (Equiv.addRight (k : Fin n)) _ _ fun _ => rfl
  apply mul_right_cancel₀ hr
  rw [sum_mul]
  simp only [hs, sum_sub_distrib, ← mul_sum, hv]
  change r * (∑ i, f i) - ∑ i, f i = (∑ i, f i) * (r - 1)
  ring

omit [NeZero n] in
theorem deficit_eq (z : Fin n → ℂ) :
    deficit z = (n : ℝ) * (n - (Word.correlation z).re) := by
  simp only [deficit, alignment, Word.correlation, Complex.re_sum, mul_comm (z _)]

theorem deficit_eq_hat (hg : Word.Gauge z) :
    deficit z = (n : ℝ)^2 * (1 - ‖Spectral.hat (z ∘ (ZMod.finEquiv n).symm) 1‖) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [deficit_eq, hat_one, norm_mul, norm_inv, Complex.norm_natCast]
  have hc := congrArg Complex.re hg.correlation_eq_norm
  rw [Complex.ofReal_re] at hc
  rw [hc]
  field_simp

theorem angular_eq (z : Fin n → ℂ) (hk : k ∈ layers n) :
    angular z k = Y z 1 k + deficit z / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold angular Y
  rw [sum_sub_distrib, ← Complex.re_sum, mean_ratio z hk, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, deficit_eq, mul_div_cancel_left₀ _ hn]
  simp only [norm_ratio z hk]
  ring

theorem angular_nonneg (z : Fin n → ℂ) (k : ℕ) : 0 ≤ angular z k :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (Complex.re_le_norm _)

theorem first_length (hn : 2 ≤ n) (z : Fin n → ℂ) :
    ∑ i, ‖ratio z 1 i‖ = (n : ℝ) * OddCase.sideRadius z := by
  have hk : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have h := OddCase.Y_one_eq z 1
  rw [Y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp only [norm_ratio z hk, OddCase.sideRadius]
  have hs := OddCase.sin_pi_div_pos hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [sub_left_inj] at h
  rw [h]
  field_simp

theorem edge_eq (hn : 2 ≤ n) (z : Fin n → ℂ) :
    edgeAngle z = (n : ℝ)^2 * (OddCase.sideRadius z - 1) + deficit z := by
  have hk : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  rw [edgeAngle, angular, sum_sub_distrib, first_length hn, ← Complex.re_sum,
    mean_ratio z hk, deficit_eq]
  ring

theorem control (hn : 2 ≤ n) (hi : Function.Injective z) (hg : Word.Gauge z) :
    EdgeControl z (regular n) (V z 1 1) (edgeAngle z / n)
      (‖Spectral.hat (z ∘ (ZMod.finEquiv n).symm) 1‖) (OddCase.sideRadius z) := by
  have hk : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨regular_gap_ne hk, ?_, ?_, ?_, first_length hn z, ?_⟩
  · intro j
    change 0 < ‖ratio z 1 j‖
    rw [norm_ratio z hk]
    exact X_pos hi one_pos (by omega) (by omega) j
  · change ∑ j, phi ‖ratio z 1 j‖ ≤ V z 1 1
    simp only [norm_ratio z hk]
    exact le_rfl
  · rw [edgeAngle, mul_div_cancel_left₀ _ hn']
    exact le_rfl
  · change ∑ j, ratio z 1 j = _
    rw [mean_ratio z hk, hat_one, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel_left₀ hn'']
    exact hg.correlation_eq_norm

end Erdos1045.Cone
