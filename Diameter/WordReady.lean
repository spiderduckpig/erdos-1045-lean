module

public import Diameter.WordRegion
public import Diameter.WordDirections
public import Diameter.FiltersEvent
public import Diameter.AlgebraFilter
public import Diameter.BoxWord
public import Diameter.EvenPairs
import Diameter.BuildGroup0376

/-!
# Passing the localized contact geometry to the finite spectral filter
-/

@[expose] public section

namespace Erdos1045.Word

open GridAngle Tail
open Secant (center)

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

theorem pair_indices {n : ℕ} [NeZero n] (p : Pair n) :
    ∃ i j : Fin n, j < i ∧ ZMod.finEquiv n i = p.val.2 + p.val.1 ∧
      ZMod.finEquiv n j = p.val.2 := by
  obtain ⟨i, hi⟩ := (ZMod.finEquiv n).surjective (p.val.2 + p.val.1)
  obtain ⟨j, hj⟩ := (ZMod.finEquiv n).surjective p.val.2
  refine ⟨i, j, ?_, hi, hj⟩
  rw [Fin.lt_def, ← finEquiv_val, ← finEquiv_val i, hi, hj]
  exact p.property

theorem grid_ratio {n : ℕ} [NeZero n] (x : Fin n → ℂ) (p : Pair n) :
    ∃ i j : Fin n, j < i ∧ ratios (grid x) p =
      (x i - x j) / (Secant.grid i - Secant.grid j) := by
  obtain ⟨i, j, hij, hi, hj⟩ := pair_indices p
  refine ⟨i, j, hij, ?_⟩
  rw [ratios, Spectral.chord, ← hi, ← hj, grid_apply, grid_apply]
  rfl

theorem ratio_caps (hi : Function.Injective z)
    (h : Secant.ChordCaps Secant.grid z (angles (2 * m)) (radii (2 * m)))
    (p : Pair (2 * m)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ratios (grid z) p ≠ 0 ∧
      ‖ratios (grid z) p‖ ≤ (radiusCap (2 * m) k : ℝ) ∧
      |(ratios (grid z) p).arg| ≤ (angleCap (2 * m) k : ℝ) := by
  obtain ⟨i, j, hij, he⟩ := grid_ratio z p
  obtain ⟨hl, hu⟩ := layer_bounds hij
  rw [he]
  exact ⟨layer i j, hl, by omega,
    div_ne_zero (sub_ne_zero.mpr (hi.ne hij.ne'))
      (sub_ne_zero.mpr (Secant.grid_injective.ne hij.ne')), h i j hij⟩

theorem Realization.ready (h : Realization s z) (hz : Optimal z)
    (hr : Region m (angles (2 * m)) (radii (2 * m)) (table (2 * m)).tau (table (2 * m)).delta) :
    Filters.Ready s z (matchDirection z) (grid (center z)) := by
  refine ⟨?_, Frozen.center_period z, ?_, ?_, ?_,
    Filters.crossing_of_rotations h.anti h.contacts (hr.rotations s z hz h),
    ratio_caps h.injective (hr.caps s z hz h), ?_⟩
  · intro i
    rw [Frozen.grid_half, Box.field_half h.anti]
    rfl
  · intro i
    rw [Frozen.grid_half, matchDirection_half]
    rfl
  · exact (sum_grid (fun i => Real.sin (matchDirection z i))).trans
      (h.contacts.sin_sum h.gauge)
  · intro i
    simp only [Frozen.vertex_split z, Frozen.diameter_direction z h.contacts, Spectral.angleField,
      Frozen.direction, cis]
    ring
  · apply EvenTrial.log_ratios_optimal
    rwa [Frozen.grid_comp]

end Erdos1045.Word
