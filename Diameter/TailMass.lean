module

public import Diameter.Defs
public import Diameter.TailMean
import Diameter.BuildAfterConeCapSmall

/-!
# Angular mass estimates for the absolute potential
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset Spectral

variable {n : ℕ} [NeZero n]

/-- The moduli of the nonconstant Fourier coefficients of the absolute potential. -/
def centeredHat (g : Fin n → ℝ) (k : ZMod n) : ℝ :=
  ‖hat (realList (fluctuation (grid g))) k‖

def angularMass (g : Fin n → ℝ) : ℝ :=
  ∑ k : ZMod n, sine n k.val * centeredHat g k ^ 2

def differenceMass (g : Fin n → ℝ) : ℝ :=
  ∑ k : ZMod n, (sine n k.val * ‖hat (realList (grid g)) k‖) ^ 2

theorem fluctuation_grid (g : Fin n → ℝ) :
    fluctuation (grid g) = grid (fun i => |g i| - mean (fun j => |g j|)) := by
  funext i
  rw [fluctuation, mean, ← sum_grid]
  rfl

theorem centered_sq (g : Fin n → ℝ) :
    ∑ k, centeredHat g k ^ 2 = mean (fun i => g i ^ 2) - mean (fun i => |g i|) ^ 2 := by
  let M := mean (fun i => |g i|)
  unfold centeredHat
  rw [fluctuation_grid, ← mean_sq]
  have he : (fun i => (|g i| - M) ^ 2) =
      (fun i => g i ^ 2 - (2 * M) * |g i| + M ^ 2) := by
    funext i
    rw [sub_sq, sq_abs]
    ring
  change mean (fun i => (|g i| - M) ^ 2) = _
  rw [he, mean_add, mean_sub, mean_mul, mean_const]
  unfold M
  ring

theorem centered_diff (g : Fin n → ℝ) :
    (∑ k : ZMod n, (sine n k.val * centeredHat g k) ^ 2) ≤ differenceMass g := by
  have he : (∑ i, forward (fluctuation (grid g)) i ^ 2) ≤
      ∑ i, forward (grid g) i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    simp only [forward, fluctuation, sub_sub_sub_cancel_right]
    exact abs_difference _ _
  have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [← difference_energy, ← difference_energy] at hm
  exact le_of_mul_le_mul_left hm (by norm_num : (0 : ℝ) < 4)

theorem difference_T (he : Even n) (f : Fin n → ℝ) :
    differenceMass (Box.T f) ≤ (Real.pi / n) ^ 2 * mean (fun i => f i ^ 2) := by
  rw [differenceMass, mean_sq, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_hat_T he, ← mul_assoc, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ht := gamma_sine n k.val
  rw [mul_assoc, mul_comm (n : ℝ)] at ht
  exact pow_le_pow_left₀ (mul_nonneg (sine_nonneg k) (Box.gamma_nonneg _ _))
    ((le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n : ℝ))).mpr ht) 2

theorem mean_forward_T (he : Even n) (f : Fin n → ℝ) :
    (n : ℝ)⁻¹ * (∑ i, forward (grid (Box.T f)) i ^ 2) ≤
      (2 * Real.pi / n) ^ 2 * mean (fun i => f i ^ 2) := by
  rw [← difference_energy]
  exact (mul_le_mul_of_nonneg_left (difference_T he f) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

theorem angular_mass_young (g : Fin n → ℝ) :
    angularMass g ≤ 6 * (n : ℝ)⁻¹ * mean (fun i => g i ^ 2) +
      n / 24 * differenceMass g := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : (∑ k, centeredHat g k ^ 2) ≤ mean (fun i => g i ^ 2) := by
    rw [centered_sq]
    exact sub_le_self _ (sq_nonneg _)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
    (mul_le_mul_of_nonneg_left (centered_diff g) (by positivity)))
  rw [angularMass, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hz := sq_nonneg ((n : ℝ) * sine n k.val * centeredHat g k - 12 * centeredHat g k)
  field_simp
  linarith only [hz]

/-- A joint multiplier bound controls the unsigned support rows without any
assumption on the signs of the Fourier coefficients of a continuous kernel. -/
theorem angular_mass_T (he : Even n) (hn : 128 ≤ n) (f : Fin n → ℝ) :
    angularMass (Box.T f) ≤ 0.62 * (n : ℝ)⁻¹ * mean (fun i => f i ^ 2) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine (angular_mass_young (Box.T f)).trans ?_
  rw [mean_sq, mean_sq, differenceMass, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [norm_hat_T he]
  have hh := mul_le_mul_of_nonneg_right (gamma_joint he hn k)
    (sq_nonneg ‖hat (realList (grid f)) k‖)
  field_simp
  linarith only [hh]

theorem angular_mass_cs (g : Fin n → ℝ) {D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hvar : (∑ k, centeredHat g k ^ 2) ≤ D ^ 2)
    (hdiff : differenceMass g ≤ L ^ 2) :
    angularMass g ≤ D * L := by
  apply le_of_sq_le_sq _ (mul_nonneg hd hl)
  rw [angularMass, mul_pow, mul_comm (D ^ 2)]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun k : ZMod n => sine n k.val * centeredHat g k)
    (centeredHat g)
  simp only [mul_assoc, ← sq] at hc
  exact hc.trans (mul_le_mul ((centered_diff g).trans hdiff) hvar (by positivity) (sq_nonneg _))

end Erdos1045.Tail
