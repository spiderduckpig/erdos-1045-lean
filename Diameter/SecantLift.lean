module

public import Diameter.Defs
public import Diameter.Regular
public import Diameter.SecantRegular
import Diameter.BuildAfterMatrixSparsePair

/-!
# Exact completion of the prescribed center increments

A single complex Fourier coefficient supplies the tangential increments
that close the list. The construction uses only one half-period.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

theorem grid_eq_regular (n : ℕ) [NeZero n] : (grid : Fin n → ℂ) = regular n := by
  funext i
  rw [regular_eq_exp, grid_phase, Spectral.phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sum_grid (hm : 1 < m) : (∑ i : Fin m, grid i) = 0 := by
  have he : (1 : Fin m) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt hm, Fin.val_zero] at hh
    contradiction
  have h1 : grid (1 : Fin m) ≠ 1 :=
    (grid_injective.ne he).trans_eq (by rw [grid, map_zero, Spectral.w_zero])
  have h : (∑ i : Fin m, grid i) * grid (1 : Fin m) = ∑ i : Fin m, grid i := by
    simp_rw [sum_mul, ← grid_add]
    exact Equiv.sum_comp (Equiv.addRight 1) grid
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h1)
  rw [mul_sub, h, mul_one, sub_self]

theorem grid_slot_sq (i : Fin m) : grid (slot i) ^ 2 = grid i := by
  rw [grid_phase, grid_phase, slot_val, Spectral.phase, Spectral.phase, sq,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sum_mid_sq (hm : 1 < m) : (∑ i : Fin m, mid i ^ 2) = 0 := by
  simp_rw [mid, mul_pow, grid_slot_sq, ← sum_mul, sum_grid hm, zero_mul]

/-- Coefficient with midpoint phases on the negative frequency. -/
def coeff (q : Fin m → ℝ) : ℂ := (∑ i, (q i : ℂ) * conj (mid i)) / m

def freePart (q : Fin m → ℝ) (i : Fin m) : ℝ := 2 * (coeff q * mid i).im

def centerStep (q : Fin m → ℝ) (i : Fin m) : ℂ :=
  (epsilon m : ℂ) * mid i * ((q i : ℂ) + (freePart q i : ℂ) * Complex.I)

theorem coeff_conj (q : Fin m → ℝ) :
    conj (coeff q) * m = ∑ i, (q i : ℂ) * mid i := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [coeff, map_div₀, map_natCast, div_mul_cancel₀ _ hm, map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

private theorem freePart_eq (q : Fin m → ℝ) (i : Fin m) :
    mid i * ((freePart q i : ℂ) * Complex.I) =
      coeff q * mid i ^ 2 - conj (coeff q) := by
  have h : mid i * conj (mid i) = 1 := by rw [Complex.mul_conj', norm_mid]; simp
  rw [freePart, ← Complex.sub_conj, map_mul, mul_sub,
    show mid i * (conj (coeff q) * conj (mid i)) =
      conj (coeff q) * (mid i * conj (mid i)) by ring, h]
  ring

/-- Exact closure of the center polygon. -/
theorem sum_centerStep (hm : 1 < m) (q : Fin m → ℝ) : ∑ i, centerStep q i = 0 := by
  have he (i : Fin m) : centerStep q i = (epsilon m : ℂ) *
      ((q i : ℂ) * mid i + (coeff q * mid i ^ 2 - conj (coeff q))) := by
    rw [centerStep, ← freePart_eq]
    ring
  simp_rw [he, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_mid_sq hm,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (m : ℂ) (conj _), coeff_conj]
  ring

/-- A discrete primitive centered by its mean. -/
def primitive (d : Fin m → ℂ) (i : Fin m) : ℂ := ∑ j ∈ Iio i, d j

def centered (d : Fin m → ℂ) (i : Fin m) : ℂ :=
  primitive d i - (∑ j, primitive d j) / m

theorem sum_centered (d : Fin m → ℂ) : ∑ i, centered d i = 0 := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [show centered d = fun i ↦ primitive d i - (∑ j, primitive d j) / m by rfl,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm,
    sub_self]

theorem centered_step {d : Fin m → ℂ} (hd : ∑ i, d i = 0) (i : Fin m) :
    centered d (i + 1) - centered d i = d i := by
  rw [centered, centered, sub_sub_sub_cancel_right, sub_eq_iff_eq_add, primitive, primitive]
  by_cases hi : i.val + 1 < m
  · have he : Iio (i + 1) = insert i (Iio i) := by
      ext j
      simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.val_add_one_of_lt' hi,
        Fin.ext_iff]
      omega
    rw [he, sum_insert (by simp)]
  · have h₁ : i + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add_eq_ite, Fin.val_one', Fin.val_zero]
      by_cases hm : m = 1
      · rw [show 1 % m = 0 by rw [hm]]
        split <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
        split <;> omega
    have h₂ : Iio i = univ.erase i := by
      ext j
      simp only [mem_Iio, mem_erase, mem_univ, and_true, Fin.lt_def, ne_eq, Fin.ext_iff]
      omega
    have h₃ : Iio (0 : Fin m) = ∅ := by ext a; simp
    rw [h₁, h₂, add_sum_erase _ _ (mem_univ i), hd, h₃, sum_empty]

end Erdos1045.Secant
