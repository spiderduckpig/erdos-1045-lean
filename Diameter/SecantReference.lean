module

public import Diameter.Defs
public import Diameter.SecantLift
public import Diameter.SecantComparison

/-!
# Word-dependent reference for the exclusion test

A prescribed real center increment is completed, centered and added to the
regular polygon. The matching and the two gauges are then identities.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset Real

variable {m : ℕ} [NeZero m]

def halfIndex (j : Fin (2 * m)) : Fin m := ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩

theorem halfIndex_slot (i : Fin m) : halfIndex (slot i) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem halfIndex_opposite (j : Fin (2 * m)) : halfIndex (j + Word.half m) = halfIndex j := by
  apply Fin.ext
  change (j + Word.half m).val % m = j.val % m
  rw [Word.val_add_half]
  split
  · rw [Nat.add_mod_right]
  next h =>
    rw [Nat.mod_eq_of_lt (show j.val - m < m by omega)]
    exact (Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)).trans
      (Nat.mod_eq_of_lt (show j.val - m < m by omega)) |>.symm

theorem halfIndex_next (i : Fin m) : halfIndex (slot i + 1) = i + 1 := by
  rcases slot_next i with h | h
  · rw [h, halfIndex_slot]
  · rw [h, halfIndex_opposite, halfIndex_slot]

def lift (q : Fin m → ℝ) (j : Fin (2 * m)) : ℂ :=
  grid j + centered (centerStep q) (halfIndex j)

theorem matched_lift (q : Fin m → ℝ) (i : Fin m) : matched grid (lift q) i = 1 := by
  have hh : grid (slot i) * starRingEnd ℂ (grid (slot i)) = 1 := by
    rw [Complex.mul_conj', norm_grid]; simp
  rw [matched, diameter, lift, lift, grid_opposite, halfIndex_opposite]
  exact (show _ = grid (slot i) * starRingEnd ℂ (grid (slot i)) by ring).trans hh

theorem center_lift (q : Fin m → ℝ) (j : Fin (2 * m)) :
    center (lift q) j = centered (centerStep q) (halfIndex j) := by
  rw [center, lift, lift, grid_opposite, halfIndex_opposite]
  ring

theorem increment_lift (hm : 1 < m) (q : Fin m → ℝ) (i : Fin m) :
    increment mid (epsilon m) (lift q) i = (q i : ℂ) + (freePart q i : ℂ) * Complex.I := by
  have he : (epsilon m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (epsilon_pos m).ne'
  rw [increment, center_lift, center_lift, halfIndex_next, halfIndex_slot,
    centered_step (sum_centerStep hm q), centerStep, div_eq_iff he]
  have hh : mid i * starRingEnd ℂ (mid i) = 1 := by
    rw [Complex.mul_conj', norm_mid]; simp
  calc
    _ = ((q i : ℂ) + (freePart q i : ℂ) * Complex.I) * epsilon m *
        (mid i * starRingEnd ℂ (mid i)) := by ring
    _ = _ := by rw [hh, mul_one]

theorem normal_lift (hm : 1 < m) (q : Fin m → ℝ) (i : Fin m) :
    normal mid (epsilon m) (lift q) i = q i := by
  simp [normal, increment_lift hm]

theorem transverse_lift (hm : 1 < m) (q : Fin m → ℝ) (i : Fin m) :
    transverse mid (epsilon m) (lift q) i = freePart q i := by
  simp [transverse, increment_lift hm]

theorem sum_slot_complex (f : Fin (2 * m) → ℂ) :
    ∑ i, f i = ∑ j : Fin m, (f (slot j) + f (slot j + Word.half m)) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.add_re]
    exact sum_slot (fun i ↦ (f i).re)
  · simp only [Complex.im_sum, Complex.add_im]
    exact sum_slot (fun i ↦ (f i).im)

theorem gauges_lift (q : Fin m → ℝ) : Gauges grid (lift q) := by
  constructor
  · rw [sum_slot_complex]
    have h (i : Fin m) : lift q (slot i) + lift q (slot i + Word.half m) =
        2 * centered (centerStep q) i := by
      rw [lift, lift, grid_opposite, halfIndex_opposite, halfIndex_slot]
      ring
    simp_rw [h, ← mul_sum, sum_centered, mul_zero]
  · rw [← (grid_frame m).twice_sum]
    simp only [tangent, matched_lift, Complex.one_im, sum_const_zero, mul_zero]

def forced (s : Fin (2 * m) → Bool) (i : Fin m) : ℝ :=
  2 * m * tan (step m / 2) * sign s i

def reference (s : Fin (2 * m) → Bool) : Fin (2 * m) → ℂ := lift (forced s)

theorem normal_reference (hm : 1 < m) (s : Fin (2 * m) → Bool) (i : Fin m) :
    sign s i * epsilon m * normal mid (epsilon m) (reference s) i = 2 * (1 - cosine m) := by
  rw [reference, normal_lift hm, forced, ← amplitude m]
  linear_combination epsilon m * (2 * m * tan (step m / 2)) * sign_sq s i

/-- The geometric inputs of the exclusion test now follow from the
center-completion formula. -/
theorem exclusion_of_reference {s : Fin (2 * m) → Bool} {B U L K : PairArray (2 * m)}
    {lam : Fin (2 * m) → ℝ} {t τ δ : ℝ} (hm : 1 < m)
    (hi : Function.Injective (reference s))
    (hp : PairTests grid (reference s) B U L K)
    (hn : SecantMatrix.NegDef (losingMatrix s (reference s) L K lam t τ δ)) :
    Exclusion s (reference s) L K B U lam t τ δ :=
  ⟨hi, gauges_lift _, matched_lift _, normal_reference hm s, hp, hn⟩

end Erdos1045.Secant
