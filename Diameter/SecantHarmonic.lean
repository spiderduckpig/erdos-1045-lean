module

public import Diameter.Defs
public import Diameter.SecantSector
public import Diameter.Fourier
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Diameter.BuildAfterStationarySine10

/-!
# Point evaluation for the half-period chord energy

On the grid of order `m`, omitting the constant Fourier mode costs the
reciprocal sum of `k (m - k)`. Its exact value gives the harmonic term of
the radial-energy estimate.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset

variable {m : ℕ} [NeZero m]

/-- The zero mode contributes zero, so this is the harmonic sum through `m-1`. -/
def harmonic (m : ℕ) [NeZero m] : ℝ := ∑ k : ZMod m, 1 / (k.val : ℝ)

theorem harmonic_nonneg (m : ℕ) [NeZero m] : 0 ≤ harmonic m :=
  sum_nonneg fun _ _ ↦ by positivity

theorem finEquiv_val (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m => rfl

theorem harmonic_eq_sum (m : ℕ) [NeZero m] :
    harmonic m = ∑ i ∈ range m, 1 / (i : ℝ) := by
  unfold harmonic
  rw [← Equiv.sum_comp (ZMod.finEquiv m).toEquiv]
  change (∑ i : Fin m, 1 / ((ZMod.finEquiv m i).val : ℝ)) = _
  simp_rw [finEquiv_val]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ 1 / (i : ℝ)) m

private def weight (k : ZMod m) : ℝ := (k.val : ℝ) * ((m : ℝ) - k.val)

private theorem weight_pos {k : ZMod m} (hk : k ≠ 0) : 0 < weight k := by
  have h1 : 0 < (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)
  have h2 : (k.val : ℝ) < m := by exact_mod_cast k.val_lt
  exact mul_pos h1 (sub_pos.mpr h2)

private theorem weight_nonneg (k : ZMod m) : 0 ≤ weight k := by
  by_cases hk : k = 0
  · simp [weight, hk]
  · exact (weight_pos hk).le

private theorem weight_reciprocal (k : ZMod m) :
    (weight k)⁻¹ = (1 / (k.val : ℝ) + 1 / ((-k).val : ℝ)) * (m : ℝ)⁻¹ := by
  by_cases hk : k = 0
  · simp [weight, hk]
  have : NeZero k := ⟨hk⟩
  have h1 : 0 < (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)
  have h2 : (k.val : ℝ) < m := by exact_mod_cast k.val_lt
  have h3 := sub_pos.mpr h2
  have hm := h1.trans h2
  rw [weight, ZMod.val_neg_of_ne_zero, Nat.cast_sub k.val_lt.le]
  field_simp
  ring

private theorem sum_weight_reciprocal (m : ℕ) [NeZero m] :
    ∑ k : ZMod m, (weight k)⁻¹ = 2 * harmonic m / m := by
  have h : (∑ k : ZMod m, 1 / ((-k).val : ℝ)) = harmonic m :=
    Equiv.sum_comp (Equiv.neg (ZMod m)) (fun k ↦ 1 / (k.val : ℝ))
  simp_rw [weight_reciprocal, ← sum_mul, sum_add_distrib, h]
  unfold harmonic
  ring

/-- The zero-mean point-evaluation inequality on a cyclic grid of any order. -/
theorem point_energy {f : ZMod m → ℂ} (hf : ∑ i, f i = 0) (i : ZMod m) :
    ‖f i‖ ^ 2 ≤ 4 * harmonic m / (m : ℝ) ^ 2 * Spectral.energy f := by
  have h0 : Spectral.hat f 0 = 0 := by rw [Spectral.hat_zero, hf, mul_zero]
  have htri : ‖f i‖ ≤ ∑ k, ‖Spectral.hat f k‖ := by
    calc
      _ = ‖∑ k, Spectral.hat f k * Spectral.w (i * k)‖ := congrArg norm (Spectral.inversion f i).symm
      _ ≤ ∑ k, ‖Spectral.hat f k * Spectral.w (i * k)‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, Spectral.norm_w, mul_one]
  have hcs : (∑ k, ‖Spectral.hat f k‖) ^ 2 ≤
      (∑ k : ZMod m, (weight k)⁻¹) * ∑ k, weight k * ‖Spectral.hat f k‖ ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun k _ ↦ inv_nonneg.mpr (weight_nonneg k))
      (fun k _ ↦ mul_nonneg (weight_nonneg k) (sq_nonneg _))
    intro k _
    by_cases hk : k = 0
    · simp [hk, h0]
    rw [← mul_assoc, inv_mul_cancel₀ (weight_pos hk).ne', one_mul]
  apply (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
  refine hcs.trans_eq ?_
  rw [sum_weight_reciprocal, Spectral.energy_eq_sum]
  unfold weight
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  field_simp
  ring

/-- The regular half-grid and its chord weights. -/
def grid (i : Fin m) : ℂ := Spectral.w (ZMod.finEquiv m i)

def gridWeight (i j : Fin m) : ℝ := 16 / ‖grid i - grid j‖ ^ 2

theorem gridWeight_nonneg : WeightsNonneg (gridWeight (m := m)) :=
  fun _ _ _ ↦ by unfold gridWeight; positivity

def onGrid (X : Fin m → ℝ) (j : ZMod m) : ℂ :=
  (X ((ZMod.finEquiv m).symm j) : ℂ)

private theorem grid_iff (X : Fin m → ℝ) (i : Fin m) :
    onGrid X (ZMod.finEquiv m i) = (X i : ℂ) := by simp [onGrid]

omit [NeZero m] in
private theorem full_pair_sum (F : Fin m → Fin m → ℝ) (hf : ∀ i j, F i j = F j i)
    (h0 : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j ∈ Iio i, F i j := by
  have he (i : Fin m) : univ.erase i = Ioi i ∪ Iio i := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hs : (∑ i, ∑ j ∈ Ioi i, F i j) = ∑ i, ∑ j ∈ Iio i, F i j := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun i ↦ ⟨i.2, i.1⟩) (fun i ↦ ⟨i.2, i.1⟩) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · exact fun i _ ↦ hf _ _
  have he' (i : Fin m) : ∑ j, F i j = (∑ j ∈ Ioi i, F i j) + ∑ j ∈ Iio i, F i j := by
    rw [← sum_erase _ (h0 i), he, sum_union (disjoint_Ioi_Iio _)]
  simp_rw [he', sum_add_distrib, hs, two_mul]

private theorem full_energy (f : ZMod m → ℂ) :
    2 * Spectral.energy f =
      ∑ i : Fin m, ∑ j : Fin m,
        ‖(f (ZMod.finEquiv m j) - f (ZMod.finEquiv m i)) / (grid j - grid i)‖ ^ 2 := by
  unfold Spectral.energy
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sum_comm]
  symm
  refine Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun i ↦ ?_
  refine Fintype.sum_equiv ((ZMod.finEquiv m).toEquiv.trans
    (Equiv.subRight (ZMod.finEquiv m i))) _ _ fun j ↦ ?_
  change _ = ‖Spectral.chord f (ZMod.finEquiv m j - ZMod.finEquiv m i)
    (ZMod.finEquiv m i)‖ ^ 2
  simp only [Spectral.chord, add_sub_cancel, grid]

theorem energy_grid (X : Fin m → ℝ) :
    energy gridWeight X = 16 * Spectral.energy (onGrid X) := by
  let F (i j : Fin m) := gridWeight i j * (X i - X j) ^ 2
  have hs (i j : Fin m) : F i j = F j i := by
    simp only [F, gridWeight, norm_sub_rev (grid i) (grid j), sub_sq_comm (X i) (X j)]
  have h : 2 * Spectral.energy (onGrid X) * 16 = ∑ i, ∑ j, F i j := by
    rw [full_energy]
    simp_rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [grid_iff, grid_iff, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      div_pow, sq_abs, norm_sub_rev (grid j), sub_sq_comm (X j)]
    unfold F gridWeight
    ring
  rw [full_pair_sum F hs (fun i ↦ by simp [F])] at h
  change (∑ i, ∑ j ∈ Iio i, F i j) = _
  linarith only [h]

/-- Exact pointwise bound in the normalization of the half-period matrix. -/
theorem point_grid {X : Fin m → ℝ} (hX : ∑ i, X i = 0) (i : Fin m) :
    |X i| ^ 2 ≤ harmonic m / (2 * (m : ℝ)) ^ 2 * energy gridWeight X := by
  have h0 : ∑ j, onGrid X j = 0 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv m).toEquiv]
    change (∑ i, onGrid X (ZMod.finEquiv m i)) = _
    simp_rw [grid_iff, ← Complex.ofReal_sum, hX, Complex.ofReal_zero]
  have h := point_energy h0 (ZMod.finEquiv m i)
  rw [grid_iff, Complex.norm_real, Real.norm_eq_abs] at h
  rw [energy_grid]
  exact h.trans_eq (by ring)

end Erdos1045.Secant
