module

public import Diameter.ConvexTurn

@[expose] public section

noncomputable section

namespace Erdos1045

open scoped Real
open Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- Lift of the directions of the positively oriented sides, normalized at side zero. -/
def sideAngle (z : Fin n → ℂ) : ℕ → ℝ
  | 0 => (boundaryChord z 1 0).arg
  | i + 1 => sideAngle z i + planeTurn (boundaryChord z 1 i) (boundaryChord z 1 (i + 1))

theorem sideAngle_succ (z : Fin n → ℂ) (i : ℕ) :
    sideAngle z (i + 1) =
      sideAngle z i + planeTurn (boundaryChord z 1 i) (boundaryChord z 1 (i + 1)) := by
  rw [sideAngle]

theorem sideAngle_coe (z : Fin n → ℂ) (i : ℕ) :
    (sideAngle z i : Real.Angle) = (boundaryChord z 1 i).arg := by
  induction i with
  | zero => rw [sideAngle]
  | succ i ih =>
    rw [sideAngle, Real.Angle.coe_add, ih, planeTurn_coe, add_sub_cancel]

theorem BoundaryOrder.sideAngle_step (ho : BoundaryOrder z) (hn : 3 ≤ n) (i : ℕ) :
    0 < sideAngle z (i + 1) - sideAngle z i ∧ sideAngle z (i + 1) - sideAngle z i < π := by
  rw [sideAngle, add_sub_cancel_left]
  exact planeTurn_pos (ho.chord_det i (by decide : 0 < 1) le_rfl hn)

namespace BoundaryOrder

/-- Lift of the rays from the first vertex. -/
private def ray (z : Fin n → ℂ) (i : ℕ) : ℝ :=
  (boundaryChord z 1 0).arg + planeTurn (boundaryChord z 1 0) (boundaryChord z i 0)

private theorem ray_coe (z : Fin n → ℂ) (i : ℕ) :
    (ray z i : Real.Angle) = (boundaryChord z i 0).arg := by
  rw [ray, Real.Angle.coe_add, planeTurn_coe, add_sub_cancel]

private theorem ray_bound (ho : BoundaryOrder z) {i : ℕ} (hi : 0 < i) (hin : i < n) :
    (boundaryChord z 1 0).arg ≤ ray z i ∧ ray z i < (boundaryChord z 1 0).arg + π := by
  unfold ray
  rcases (show 1 ≤ i from hi).eq_or_lt with h | h
  · rw [← h, planeTurn_self, add_zero]
    exact ⟨le_rfl, lt_add_of_pos_right _ Real.pi_pos⟩
  · have hp := planeTurn_pos (ho.fan_det 0 (by decide : 0 < 1) h hin)
    exact ⟨le_add_of_nonneg_right hp.1.le, add_lt_add_right hp.2 _⟩

private theorem ray_step (ho : BoundaryOrder z) {i : ℕ} (hi : 0 < i) (hin : i + 1 < n) :
    0 < ray z (i + 1) - ray z i ∧ ray z (i + 1) - ray z i < π := by
  have hm := ho.ray_bound hi (by omega)
  have hn := ho.ray_bound (Nat.succ_pos i) hin
  exact turn_bounds_of_det_pos (by rw [Real.Angle.coe_sub, ray_coe, ray_coe])
    (ho.fan_det 0 hi (Nat.lt_succ_self i) hin) (by linarith) (by linarith)

private theorem ray_side_det (ho : BoundaryOrder z) {i : ℕ} (hi : 0 < i) (hin : i + 1 < n) :
    0 < planeDet (boundaryChord z i 0) (boundaryChord z 1 i) := by
  have he : boundaryChord z 1 i = boundaryChord z (i + 1) 0 - boundaryChord z i 0 := by
    simp [boundaryChord, Nat.cast_add]
  have h := ho.fan_det 0 hi (Nat.lt_succ_self i) hin
  rw [he]
  simp only [planeDet, Complex.sub_re, Complex.sub_im] at h ⊢
  linarith only [h]

private theorem ray_side_last (hz : Function.Injective z) {i : ℕ} (hi : 0 < i)
    (hin : i + 1 = n) :
    planeTurn (boundaryChord z i 0) (boundaryChord z 1 i) = π := by
  have he : boundaryChord z 1 i = -boundaryChord z i 0 := by
    have ha : (i : Fin n) + 1 = 0 := by
      rw [← Nat.cast_add_one, hin, Fin.natCast_self]
    simp [boundaryChord, ha]
  rw [he]
  exact planeTurn_neg (boundaryChord_ne hz hi (by omega) 0)

private theorem ray_side_bound (ho : BoundaryOrder z) (hz : Function.Injective z)
    {i : ℕ} (hi : 0 < i) (hin : i < n) :
    0 < planeTurn (boundaryChord z i 0) (boundaryChord z 1 i) ∧
      planeTurn (boundaryChord z i 0) (boundaryChord z 1 i) ≤ π := by
  rcases (show i + 1 ≤ n from hin).eq_or_lt with h | h
  · rw [ray_side_last hz hi h]
    exact ⟨Real.pi_pos, le_rfl⟩
  · have ht := planeTurn_pos (ho.ray_side_det hi h)
    exact ⟨ht.1, ht.2.le⟩

private def fromRay (z : Fin n → ℂ) (i : ℕ) : ℝ :=
  ray z i + planeTurn (boundaryChord z i 0) (boundaryChord z 1 i)

private theorem fromRay_coe (z : Fin n → ℂ) (i : ℕ) :
    (fromRay z i : Real.Angle) = (boundaryChord z 1 i).arg := by
  rw [fromRay, Real.Angle.coe_add, ray_coe, planeTurn_coe, add_sub_cancel]

private theorem sideAngle_fromRay (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hn : 3 ≤ n) {i : ℕ} (hi : 0 < i) (hin : i < n) :
    sideAngle z i = fromRay z i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi' : i = 0
    · subst i
      simp [sideAngle, fromRay, ray, planeTurn_self]
    have hind := ih (by omega) (by omega)
    have hco : ((fromRay z (i + 1) - fromRay z i : ℝ) : Real.Angle) =
        (boundaryChord z 1 (i + 1)).arg - (boundaryChord z 1 i).arg := by
      rw [Real.Angle.coe_sub, fromRay_coe, fromRay_coe]
    have hu := ho.ray_side_bound hz (show 0 < i by omega) (by omega)
    have hv := ho.ray_side_bound hz hi hin
    have hr := ho.ray_step (show 0 < i by omega) hin
    have hlo : -π < fromRay z (i + 1) - fromRay z i := by
      unfold fromRay
      linarith
    have hhi : fromRay z (i + 1) - fromRay z i < 2 * π := by
      unfold fromRay
      linarith
    have ht := turn_bounds_of_det_pos hco (ho.chord_det i (by decide : 0 < 1) le_rfl hn) hlo hhi
    rw [sideAngle, hind, planeTurn_eq hco hlo ht.2.le, add_sub_cancel]

/-- The total turn is exactly one revolution, determined by the fan
from the first vertex and the last side returning along the final ray. -/
theorem sideAngle_full (ho : BoundaryOrder z) (hz : Function.Injective z) (hn : 3 ≤ n) :
    sideAngle z n = sideAngle z 0 + 2 * π := by
  let i := n - 1
  have hi : 0 < i := by unfold i; omega
  have hin : i + 1 = n := by unfold i; omega
  have hm := ho.ray_bound hi (by omega)
  have hs := ho.sideAngle_fromRay hz hn hi (by omega)
  rw [fromRay, ray_side_last hz hi hin] at hs
  have hco : ((sideAngle z 0 + 2 * π - sideAngle z i : ℝ) : Real.Angle) =
      (boundaryChord z 1 (i + 1)).arg - (boundaryChord z 1 i).arg := by
    have h0 : boundaryChord z 1 (i + 1) = boundaryChord z 1 0 := by
      rw [hin, ← boundaryChord_period z 1 0, zero_add]
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, sideAngle_coe, sideAngle_coe,
      Real.Angle.coe_two_pi, add_zero, h0]
  have he : sideAngle z 0 = (boundaryChord z 1 0).arg := by rw [sideAngle]
  have ht := planeTurn_eq hco (by linarith only [hm, hs, he, Real.pi_pos])
    (by linarith only [hm, hs, he])
  calc
    sideAngle z n = sideAngle z (i + 1) := congrArg (sideAngle z) hin.symm
    _ = _ := by rw [sideAngle_succ, ht, add_sub_cancel]

theorem sideAngle_period (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hn : 3 ≤ n) (i : ℕ) :
    sideAngle z (i + n) = sideAngle z i + 2 * π := by
  induction i with
  | zero => rw [zero_add, ho.sideAngle_full hz hn]
  | succ i ih =>
    rw [Nat.succ_add, sideAngle_succ, sideAngle_succ z i, ih, boundaryChord_period,
      show i + n + 1 = i + 1 + n by omega, boundaryChord_period]
    ring

end BoundaryOrder

end Erdos1045
