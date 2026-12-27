module

public import Diameter.Defs
public import Diameter.OddProduct
public import Diameter.RegularBounds
public import Diameter.RegularRigidity

/-!
# Equality in the comparison by chord entropy

A positive entropy coefficient forces every individual ratio to be one
when the product matches or exceeds the regular reference value.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Perimeter
open scoped Real Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R : ℝ}

/-- The weighted sum of layer entropies counts each unordered pair once. -/
theorem regular_pair_entropy (z : Fin n → ℂ) (hR : 0 < R) :
    (∑ i, ∑ j ∈ univ.erase i,
      phi (‖z j - z i‖ / ‖(R : ℂ) * regular n j - (R : ℂ) * regular n i‖)) =
      2 * ∑ k ∈ Icc 1 (n / 2), weight n k * V z R k := by
  let f (i j : Fin n) :=
    phi (‖z j - z i‖ / ‖(R : ℂ) * regular n j - (R : ℂ) * regular n i‖)
  have hf (i j : Fin n) : f i j = f j i := by
    unfold f
    rw [norm_sub_rev (z j) (z i), norm_sub_rev ((R : ℂ) * regular n j) ((R : ℂ) * regular n i)]
  rw [OddCase.sum_ordered_eq_layers f hf]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkn : k < n := by have := mem_Icc.mp hk; omega
  unfold f V X weight
  simp_rw [OddCase.norm_scaled_regular_gap hR hkn]

theorem regular_distances_of_zero_entropy (hz : Function.Injective z) (hR : 0 < R)
    (he : (∑ k ∈ Icc 1 (n / 2), weight n k * V z R k) = 0) :
    ∀ i j, ‖z i - z j‖ = ‖(R : ℂ) * regular n i - (R : ℂ) * regular n j‖ := by
  let w (i : Fin n) := (R : ℂ) * regular n i
  have hw : Function.Injective w := by
    intro i j hij
    exact regular_injective n (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') hij)
  have hratio (i j : Fin n) (hij : i ≠ j) : 0 < ‖z i - z j‖ / ‖w i - w j‖ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hij)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hw.ne hij)))
  have hnonneg (i : Fin n) : ∀ j ∈ univ.erase i, 0 ≤ phi (‖z j - z i‖ / ‖w j - w i‖) :=
    fun j hj => phi_nonneg (hratio j i (mem_erase.mp hj).1)
  have hsum := regular_pair_entropy z hR
  rw [he, mul_zero] at hsum
  intro i j
  by_cases hij : i = j
  · simp [hij]
  have hrow := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg (hnonneg i)).mp hsum j
    (mem_univ j)
  have hcell := (sum_eq_zero_iff_of_nonneg (hnonneg j)).mp hrow i
    (mem_erase.mpr ⟨hij, mem_univ _⟩)
  have hr : ‖z i - z j‖ / ‖w i - w j‖ = 1 := by
    by_contra hne
    exact (sub_pos.mpr (Real.log_lt_sub_one_of_pos (hratio i j hij) hne)).ne' hcell
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hw.ne hij)))).mp hr

theorem regular_distances_of_entropy (hz : Function.Injective z) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε)
    (he : (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i)) ≤
      -ε * ∑ k ∈ Icc 1 (n / 2), weight n k * V z R k)
    (hd : R ^ (n * (n - 1)) * (n : ℝ) ^ n ≤ Δ z) :
    ∀ i j, ‖z i - z j‖ = ‖(R : ℂ) * regular n i - (R : ℂ) * regular n j‖ := by
  have hn := NeZero.pos n
  have hl := Real.log_le_log (by positivity) hd
  rw [← sub_nonneg, OddCase.log_Δ_eq_layers hz hR] at hl
  apply regular_distances_of_zero_entropy hz hR
  refine le_antisymm ?_ (OddCase.total_V_nonneg hz hR)
  by_contra! hpos
  linarith only [he, hl, mul_pos hε hpos]

/-- A positive entropy estimate at any radius up to the odd regular
radius is sufficient to identify all distances of a maximizer. -/
theorem Optimal.oddRegular_distances_of_entropy (hz : Optimal z)
    (hn : 3 ≤ n) (ho : Odd n) (hR : 0 < R)
    (hs : R ≤ (Real.cos (π / (2 * n)))⁻¹)
    {ε : ℝ} (hε : 0 < ε)
    (he : (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i)) ≤
      -ε * ∑ k ∈ Icc 1 (n / 2), weight n k * V z R k) :
    ∀ i j, ‖z i - z j‖ = ‖oddRegular n i - oddRegular n j‖ := by
  have hc := regular_cos_pos (n := n) (by omega)
  have hd := hz.maximal (oddRegular_feasible hn ho)
  unfold oddRegular at hd
  rw [Δ_scaled_regular, Complex.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hd
  have hu := OddCase.Δ_le_of_entropy hz.injective hR hε.le he
  have hR' : R = (Real.cos (π / (2 * n)))⁻¹ := by
    refine hs.eq_or_lt.resolve_right fun hlt => ?_
    have hpow : n * (n - 1) ≠ 0 :=
      Nat.mul_ne_zero (by omega) (by omega)
    exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hR.le hpow)
      (show 0 < (n : ℝ) ^ n by positivity)).not_ge (hd.trans hu)
  subst R
  exact regular_distances_of_entropy hz.injective hR hε he hd

end Erdos1045
