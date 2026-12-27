module

public import Diameter.Defs
public import Diameter.FrozenCrossing
public import Diameter.FrozenCone
public import Diameter.WordDirections
public import Diameter.TailFrame

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open scoped Fin.NatCast
open Tail (grid edgeReal edgeImag)
open Word (cis half matchDirection)
open Erdos1045.Spectral (w chord)

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem grid_apply {α : Type*} (z : Fin n → α) (i : Fin n) : grid z (ZMod.finEquiv n i) = z i :=
  congrArg z ((ZMod.finEquiv n).symm_apply_apply _)

theorem grid_comp {α : Type*} (z : Fin n → α) : grid z ∘ ZMod.finEquiv n = z :=
  funext (grid_apply z)

theorem ratio_eq (z : Fin n → ℂ) (k : ℕ) (i : Fin n) :
    Cone.ratio z k i = chord (grid z) k (ZMod.finEquiv n i) := by
  have h : (k : ZMod n) = ZMod.finEquiv n (k : Fin n) := by
    rw [← Tail.finEquiv_cast, Fin.val_natCast, ZMod.natCast_mod]
  simp only [Cone.ratio, Cone.chord, Cone.displacement, chord,
    h, ← map_add, Cone.w_finEquiv, grid_apply]

theorem ratio_one (z : Fin n → ℂ) (i : Fin n) :
    Cone.ratio z 1 i = chord (grid z) 1 (ZMod.finEquiv n i) := by
  rw [ratio_eq, Nat.cast_one]

theorem half_equiv (m : ℕ) [NeZero m] :
    ZMod.finEquiv (2 * m) (half m) = (m : ZMod (2 * m)) := by
  rw [← Tail.finEquiv_cast, Word.val_half]

theorem grid_half {α : Type*} (z : Fin (2 * m) → α) (i : ZMod (2 * m)) :
    grid z (i + m) = z ((ZMod.finEquiv _).symm i + half m) := by
  rw [← half_equiv, grid, map_add, RingEquiv.symm_apply_apply]

variable (z : Fin (2 * m) → ℂ) {s : Fin (2 * m) → Bool}

theorem center_period (i : ZMod (2 * m)) :
    grid (Secant.center z) (i + m) = grid (Secant.center z) i := by
  rw [grid_half, Secant.center_half]
  rfl

theorem diameter_period (i : ZMod (2 * m)) :
    grid (Secant.diameter z) (i + m) = -grid (Secant.diameter z) i := by
  rw [grid_half, Secant.diameter_half]
  rfl

theorem vertex_split :
    grid z = fun i => grid (Secant.diameter z) i + grid (Secant.center z) i := by
  funext i
  exact ((Word.center_add_diameter z _).symm.trans (add_comm _ _))

theorem diameter_direction (hc : Word.Contacts s z) :
    grid (Secant.diameter z) = direction (grid (matchDirection z)) := by
  funext i
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv _).surjective i
  rw [grid_apply, hc.diameter_eq, direction, Cone.w_finEquiv, grid_apply]

theorem ratio_split (i : Fin (2 * m)) :
    Cone.ratio z 1 i =
      chord (grid (Secant.diameter z)) 1 (ZMod.finEquiv _ i) +
      chord (grid (Secant.center z)) 1 (ZMod.finEquiv _ i) ∧
    Cone.ratio z 1 (i + half m) =
      chord (grid (Secant.diameter z)) 1 (ZMod.finEquiv _ i) -
      chord (grid (Secant.center z)) 1 (ZMod.finEquiv _ i) := by
  simp only [ratio_one, vertex_split z, Tail.chord_add, map_add, half_equiv,
    Tail.chord_anti rfl (diameter_period z), Tail.chord_shift rfl (center_period z), sub_eq_add_neg,
    and_self]

theorem actual_direction (hn : 1 < 2 * m) (hc : Word.Contacts s z) (i : Fin (2 * m)) :
    Direction (2 * m) (midpoint (matchDirection z i) (matchDirection z (i + 1)))
      (Tail.omegaField (matchDirection z) i)
      (chord (grid (Secant.diameter z)) 1 (ZMod.finEquiv _ i)) := by
  rw [diameter_direction z hc]
  have h := direction_one hn (grid (matchDirection z)) (ZMod.finEquiv _ i)
  simpa only [← map_one (ZMod.finEquiv (2 * m)), ← map_add, grid_apply, Tail.omegaField] using h

end Erdos1045.Frozen
