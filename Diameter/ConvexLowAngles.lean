module

public import Diameter.IntervalFast
import Diameter.BuildAfterFourierLowCheck

/-!
# Support angles for the two short circles

The grid contains all roots in the small polygon. Reflection permutes the
support coefficients, so only one orientation is needed at each layer.
-/

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

open Real Cone Finset
open scoped ComplexConjugate Fin.NatCast

def lowCircle : ℕ → ℕ
  | 12 => 0x1dcd65006f3949bc07fc4a4459682f00000000003b9aca0007fc4a441dcd65001dcd650007fc4a443b9aca000000000059682f0007fc4a446f3949bc1dcd6500773594003b9aca006f3949bc59682f0059682f006f3949bc3b9aca0077359400
  | 14 => 0x21be3fa5714e7ba40d00fcc660c47d0a017e91d848de3066017e91d82e57639a0d00fcc6167116f621be3fa505e7185c3b9aca00000000005577545b05e7185c6a34973a167116f675b702282e57639a75b7022848de30666a34973a60c47d0a5577545b714e7ba43b9aca0077359400
  | _ => 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem lowCircle12 : nodesOK (lowCircle 12) 12 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem lowCircle14 : nodesOK (lowCircle 14) 14 := by decide +kernel

def lowDenom (n k : ℕ) : CQI := (node (lowCircle n) k).box - one

def lowBase (n k : ℕ) : CQI := ((lowDenom n 1 / lowDenom n k).round S)

def lowVec (n k : ℕ) (r : Input) (v flag : Bool) : CQI :=
  ((aim (r.b) * orient v (lowBase n k)).scale (QI.point (weight n k flag))).round S

def lowForm (n k : ℕ) (r : Input) (v flag : Bool) : Plane := squarePlane (lowVec n k r v flag) (offset r n)

def lowTick (n k : ℕ) (r : Input) (v : Bool) (j : ℕ) : ℤ :=
  let g := (node (lowCircle n) j).flip v
  let x := if j < k then (lowForm n k r v true).atCell g else (lowForm n k r v false).atCell g
  ceilRoot x - r.shift

variable {n k : ℕ} [NeZero n]

theorem lowBase_holds (hn : 2 ≤ n) (hk : k < n) (hc : nodesOK (lowCircle n) n)
    (hd : (lowDenom n k).normSq.Away) : (lowBase n k).Holds (basis n k) := by
  have h₁ := (hc.box (by omega : 1 < n)).sub one_holds
  have h₂ := (hc.box hk).sub one_holds
  rw [Nat.cast_one] at h₁
  exact (h₁.div h₂ hd).round S S_pos

theorem lowTick_bound (r : Input) (hn : 2 ≤ n) (hk : k < n) (hc : nodesOK (lowCircle n) n)
    (hd : (lowDenom n k).normSq.Away) (v : Bool) (j : Fin n) :
    price (num (r.shift) : ℝ) (priceCoeff k (r.b) v j) ≤
      (lowTick n k r v j.val : ℝ) / S := by
  let q := aim_holds (r.b)
  have h₁ := ((q.mul (orient_holds (lowBase_holds hn hk hc hd) v)).scale
    (QI.holds_point (weight n k (decide (j.val < k))))).round S S_pos
  have hs : (CQI.point 0 (num (r.shift))).Holds
      ((num (r.shift) : ℂ) * Complex.I) := by
    have h := CQI.holds_point 0 (num (r.shift))
    rw [show ((num (r.shift) : ℂ) * Complex.I) =
      ⟨((0 : ℚ) : ℝ), (num (r.shift) : ℝ)⟩ by apply Complex.ext <;> simp]
    exact h
  have h₂ := ((q.scale (QI.holds_point (-(1/(n : ℚ))))).add hs).round S S_pos
  have hz : ‖flip v (regular n j)‖ = 1 := by cases v <;> simp [flip, norm_regular]
  have h₃ := ceilRoot_sound (squarePlane_sound h₁ h₂ ((hc.sound j).flip v) hz)
  have hif : lowTick n k r v j.val =
      ceilRoot ((lowForm n k r v (decide (j.val < k))).atCell ((node (lowCircle n) j.val).flip v))
        - r.shift := by
    by_cases hh : j.val < k <;> simp [lowTick, hh]
  rw [hif]
  unfold lowForm lowVec offset
  rw [Int.cast_sub, Int.cast_natCast, sub_div, price]
  have hr : (num (r.shift) : ℝ) = (r.shift : ℝ) / S := by
    rw [num, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rw [← hr, sub_le_sub_iff_right]
  refine le_trans (le_of_eq ?_) h₃
  congr 1
  unfold priceCoeff weight
  by_cases hh : j.val < k <;> simp [hh] <;> ring

variable {r : Input}

/-- One direction suffices, since reflection permutes the coefficients. -/
def LowHalf (n k : ℕ) (r : Input) : Prop :=
  (lowDenom n k).normSq.Away ∧ (costBox n).Away ∧ (0 ≤ r.b ∧ r.b ≤ 3) ∧
  (totals (lowTick n k r false) n).OK (num r.shift) (energyBox n r).hi r.U (target n r).lo

instance (n k : ℕ) (r : Input) : Decidable (LowHalf n k r) := by unfold LowHalf; infer_instance

theorem LowHalf.support (h : LowHalf n k r) (hn : 2 ≤ n) (hl : 1 ≤ k) (hk : k < n)
    (hc : nodesOK (lowCircle n) n) (v : Bool) :
    Support (n := n) (priceCoeff k r.b v)
      (num r.shift) (energy n r.D) r.U (correlation n r.D) r.b := by
  refine price_reflect hl hk ?_ v
  obtain ⟨hd, he, _, hv⟩ := h
  let f := lowTick n k r false
  have ha : (0 : ℝ) ≤ num r.shift := Rat.cast_nonneg.mpr (by unfold num; positivity)
  have hm : 0 ≤ ((totals f n).top : ℝ) := by
    rw [Totals.top, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact div_nonneg (by exact_mod_cast upper_nonneg f n) pos.le
  refine ⟨fun j ↦ (f j.val : ℝ)/S, (totals f n).top, ha, hm,
    lowTick_bound r hn hk hc hd false, ?_, ?_⟩
  · intro j
    rw [Totals.top, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_upper f n j j.isLt)) pos.le
  · rw [sum_eq, var_eq]
    refine lt_of_le_of_lt ?_ (hv.sound.trans_le (target_sound n r).1)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (energy_sound n r he).2 ha) le_rfl) le_rfl) le_rfl

theorem LowHalf.angle {z : Fin n → ℂ} (h : LowHalf n k r) (hn : 2 ≤ n) (hl : 1 ≤ k)
    (hk : k < n) (hc : nodesOK (lowCircle n) n)
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z)
    (hd : Cone.alignment z (regular n) ≤ (r.D : ℝ))
    (he : Perimeter.V z 1 1 ≤ (r.U : ℝ)) (i : Fin n) :
    |(Cone.ratio z k i).arg| ≤ (r.b : ℝ) := by
  have hb : (0 : ℝ) ≤ (r.b : ℝ) := Rat.cast_nonneg.mpr h.2.2.1.1
  have hu : (r.b : ℝ) ≤ 3 := by exact_mod_cast h.2.2.1.2
  exact normalized_angle hn ho hg hz hd he hk.le hb (hu.trans Real.pi_gt_three.le)
    (h.support hn hl hk hc) i

end Erdos1045.GridAngle.Ticks

