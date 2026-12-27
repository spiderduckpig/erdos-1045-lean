module

public import Diameter.ConvexSide

@[expose] public section

noncomputable section

namespace Erdos1045

open scoped Real
open Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- A simultaneous choice of real lifts, measured from the outgoing side. -/
def chordAngle (z : Fin n → ℂ) (k i : ℕ) : ℝ :=
  sideAngle z i + planeTurn (boundaryChord z 1 i) (boundaryChord z k i)

theorem chordAngle_coe (z : Fin n → ℂ) (k i : ℕ) :
    (chordAngle z k i : Real.Angle) = (boundaryChord z k i).arg := by
  rw [chordAngle, Real.Angle.coe_add, sideAngle_coe, planeTurn_coe, add_sub_cancel]

theorem boundaryChord_polar (z : Fin n → ℂ) (k i : ℕ) :
    boundaryChord z k i =
      (‖boundaryChord z k i‖ : ℂ) * Complex.exp ((chordAngle z k i : ℂ) * Complex.I) :=
  complex_eq_norm_exp_of_angle (chordAngle_coe z k i)

namespace BoundaryOrder

theorem chordAngle_period (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hn : 3 ≤ n) (k i : ℕ) :
    chordAngle z k (i + n) = chordAngle z k i + 2 * π := by
  rw [chordAngle, ho.sideAngle_period hz hn, boundaryChord_period, boundaryChord_period,
    chordAngle]
  ring

theorem chordAngle_from_side (ho : BoundaryOrder z) (i : ℕ)
    {k : ℕ} (hk : 0 < k) (hkn : k < n) :
    0 ≤ chordAngle z k i - sideAngle z i ∧ chordAngle z k i - sideAngle z i < π := by
  rw [chordAngle, add_sub_cancel_left]
  rcases (show 1 ≤ k from hk).eq_or_lt with h | h
  · rw [← h, planeTurn_self]
    exact ⟨le_rfl, Real.pi_pos⟩
  · have hp := planeTurn_pos (ho.fan_det i (by decide : 0 < 1) h hkn)
    exact ⟨hp.1.le, hp.2⟩

theorem chordAngle_step (ho : BoundaryOrder z) (i : ℕ)
    {k : ℕ} (hk : 0 < k) (hkn : 1 + k < n) :
    0 < chordAngle z k (i + 1) - chordAngle z k i ∧
      chordAngle z k (i + 1) - chordAngle z k i < π := by
  have ha := ho.chordAngle_from_side i hk (by omega)
  have hb := ho.chordAngle_from_side (i + 1) hk (by omega)
  have hc := ho.sideAngle_step (by omega) i
  exact turn_bounds_of_det_pos (by rw [Real.Angle.coe_sub, chordAngle_coe, chordAngle_coe])
    (ho.chord_det i (by decide : 0 < 1) hk hkn) (by linarith) (by linarith)

/-- Overlapping chords turn strictly between zero and a half turn unless
they are each other's reversal. The assertion also includes adjacent chords. -/
theorem chordAngle_span (ho : BoundaryOrder z) (i : ℕ)
    {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hkn : r + k < n) :
    0 < chordAngle z k (i + r) - chordAngle z k i ∧
      chordAngle z k (i + r) - chordAngle z k i < π := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · subst r
      exact ho.chordAngle_step i hrk hkn
    have ha := ih (by omega) (by omega) (by omega)
    have hb := ho.chordAngle_step (i + r) (show 0 < k by omega) (by omega)
    rw [Nat.add_assoc] at hb
    exact turn_bounds_of_det_pos (by rw [Real.Angle.coe_sub, chordAngle_coe, chordAngle_coe])
      (ho.chord_det i hr hrk hkn) (by linarith only [ha, hb, Real.pi_pos])
      (by linarith only [ha, hb])

/-- The step to a reversed chord is exactly a half turn in this lift. -/
theorem chordAngle_opposite (ho : BoundaryOrder z) (hz : Function.Injective z)
    (i : ℕ) {k : ℕ} (hk : 2 ≤ k) (hkn : k + k = n) :
    chordAngle z k (i + k) - chordAngle z k i = π := by
  have ha := ho.chordAngle_span i (show 0 < k - 1 by omega) (show k - 1 ≤ k by omega)
    (by omega)
  have hb := ho.chordAngle_step (i + (k - 1)) (show 0 < k by omega) (by omega)
  rw [show i + (k - 1) + 1 = i + k by omega] at hb
  have ht : ((chordAngle z k (i + k) - chordAngle z k i - π : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, chordAngle_coe, chordAngle_coe,
      boundaryChord_opposite z hkn i, Complex.arg_neg_coe_angle
        (boundaryChord_ne hz (show 0 < k by omega) (by omega) i),
      add_sub_cancel_left, sub_self]
  have he := congrArg Real.Angle.toReal ht
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith only [ha, hb],
    by linarith only [ha, hb]⟩, Real.Angle.toReal_zero] at he
  exact sub_eq_zero.mp he

/-- A chord layer winds once. Advances by at most its offset turn by
at most `π`, including the middle layer of an even polygon. -/
theorem chord_lift (ho : BoundaryOrder z) (hz : Function.Injective z)
    {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ n / 2) :
    ∃ B : ℕ → ℝ, (∀ i : ℕ, B (i + n) = B i + 2 * π) ∧
      (∀ i r : ℕ, 0 < r → r ≤ k → 0 ≤ B (i + r) - B i ∧ B (i + r) - B i ≤ π) ∧
      (∀ i : ℕ, let d := z ((i : Fin n) + (k : Fin n)) - z (i : Fin n)
                d = (‖d‖ : ℂ) * Complex.exp ((B i : ℂ) * Complex.I)) := by
  refine ⟨chordAngle z k, ho.chordAngle_period hz (by omega) k, ?_, boundaryChord_polar z k⟩
  intro i r hr hrk
  by_cases h : r + k < n
  · have ht := ho.chordAngle_span i hr hrk h
    exact ⟨ht.1.le, ht.2.le⟩
  · have he : r = k := by omega
    subst r
    rw [ho.chordAngle_opposite hz i hk (by omega)]
    exact ⟨Real.pi_pos.le, le_rfl⟩

end BoundaryOrder

end Erdos1045
