module

public import Diameter.WordDirections
public import Diameter.WordGauge
public import Diameter.TailRotation
import Diameter.BuildAfterBaseGreenBounds

/-!
# Recovering the normalized polygon from the mean-zero angles and centers

The positive correlation fixes the direct rotation. Centering fixes the
additive constant in the centers, even if only their differences were known.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset Tail Secant
open scoped ComplexConjugate

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem Gauge.eq_of_spins {x y : Fin n → ℂ} (hx : Gauge x) (hy : Gauge y)
    {u v c : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ∀ i, u * x i = v * y i + c) :
    x = y := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ha : (∑ i, u * x i) = ∑ i, (v * y i + c) := sum_congr rfl (fun i _ => he i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.1, hy.1, mul_zero, mul_zero, zero_add,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  have hc : c = 0 := (mul_eq_zero.mp ha.symm).resolve_left hn
  simp only [hc, add_zero] at he
  have hr : u * correlation x = v * correlation y := by
    simp only [correlation, mul_sum, ← mul_assoc, he]
  have hnorm := congrArg norm hr
  rw [norm_mul, norm_mul, hu, hv, one_mul, one_mul] at hnorm
  have heq : correlation x = correlation y := by
    rw [hx.correlation_eq_norm, hnorm, ← hy.correlation_eq_norm]
  rw [heq] at hr
  have hy₀ : correlation y ≠ 0 := by
    intro h
    have hp := hy.2.2
    rw [h, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have huv := mul_right_cancel₀ hy₀ hr
  subst v
  exact funext fun i => mul_left_cancel₀ (norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero : ‖u‖ ≠ 0)) (he i)

variable {x y : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}

theorem Contacts.rephased_point (hc : Contacts s x) (i : Fin (2 * m)) :
    spin (mean (matchDirection x)) * x i =
      rotated (matchDirection x) (grid (center x)) (ZMod.finEquiv _ i) +
        regular (2 * m) i * cis (rephase (matchDirection x) i) := by
  rw [rotated, grid_apply, ← center_add_diameter x i, mul_add, hc.diameter_eq,
    mul_left_comm (spin _) (regular _ _), cis, spin_phase]
  rfl

theorem Gauge.eq_of_rephase (hx : Gauge x) (hy : Gauge y) (hc : Contacts s x)
    (hd : Contacts s y) (ht : rephase (matchDirection x) = rephase (matchDirection y))
    (hr : ∃ c : ℂ, ∀ i, rotated (matchDirection x) (grid (center x)) i =
      rotated (matchDirection y) (grid (center y)) i + c) : x = y := by
  obtain ⟨c, hr⟩ := hr
  refine hx.eq_of_spins (c := c) hy (norm_spin (mean (matchDirection x)))
    (norm_spin (mean (matchDirection y))) ?_
  intro i
  rw [hc.rephased_point, hd.rephased_point, ht, hr, add_right_comm]

end Erdos1045.Word
