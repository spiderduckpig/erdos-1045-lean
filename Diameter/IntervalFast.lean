module

public import Diameter.Defs
public import Diameter.IntervalMirror
public import Diameter.IntervalLayerCheck

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

variable {n k : ℕ} [NeZero n] {r : Input}

/-- One direction suffices, since reflection permutes the coefficients. -/
def Half (n k : ℕ) (r : Input) : Prop :=
  (denom n k).normSq.Away ∧ (costBox n).Away ∧ (0 ≤ r.b ∧ r.b ≤ 3) ∧
  (totals (tick n k r false) n).OK (num r.shift) (energyBox n r).hi r.U (target n r).lo

instance (n k : ℕ) (r : Input) : Decidable (Half n k r) := by unfold Half; infer_instance

theorem Half.support (h : Half n k r) (hn : 2 ≤ n) (hl : 1 ≤ k) (hk : k < n)
    (hc : nodesOK (circle n) n) (v : Bool) :
    Support (n := n) (priceCoeff k r.b v)
      (num r.shift) (energy n r.D) r.U (correlation n r.D) r.b := by
  refine price_reflect hl hk ?_ v
  obtain ⟨hd, he, _, hv⟩ := h
  let f := tick n k r false
  have ha : (0 : ℝ) ≤ num r.shift := Rat.cast_nonneg.mpr (by unfold num; positivity)
  have hm : 0 ≤ ((totals f n).top : ℝ) := by
    rw [Totals.top, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact div_nonneg (by exact_mod_cast upper_nonneg f n) pos.le
  refine ⟨fun j ↦ (f j.val : ℝ)/S, (totals f n).top, ha, hm,
    tick_bound r hn hk hc hd false, ?_, ?_⟩
  · intro j
    rw [Totals.top, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_upper f n j j.isLt)) pos.le
  · rw [sum_eq, var_eq]
    refine lt_of_le_of_lt ?_ (hv.sound.trans_le (target_sound n r).1)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (energy_sound n r he).2 ha) le_rfl) le_rfl) le_rfl

theorem Half.angle {z : Fin n → ℂ} (h : Half n k r) (hn : 2 ≤ n) (hl : 1 ≤ k)
    (hk : k < n) (hc : nodesOK (circle n) n)
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z)
    (hd : Cone.alignment z (regular n) ≤ (r.D : ℝ))
    (he : Perimeter.V z 1 1 ≤ (r.U : ℝ)) (i : Fin n) :
    |(Cone.ratio z k i).arg| ≤ (r.b : ℝ) := by
  have hb : (0 : ℝ) ≤ (r.b : ℝ) := Rat.cast_nonneg.mpr h.2.2.1.1
  have hu : (r.b : ℝ) ≤ 3 := by exact_mod_cast h.2.2.1.2
  exact normalized_angle hn ho hg hz hd he hk.le hb (hu.trans Real.pi_gt_three.le)
    (h.support hn hl hk hc) i

def Verified (n : ℕ) : Prop :=
  QI.allN (fun j ↦ decide (Half n (j+2) (finalInput n (j+2)))) (n/2-2) = true

instance (n : ℕ) : Decidable (Verified n) := by unfold Verified; infer_instance

omit [NeZero n] in
theorem Verified.get (h : Verified n) (hl : 2 ≤ k) (hu : k < n / 2) :
    Half n k (finalInput n k) := by
  have hj := of_decide_eq_true (QI.allN_iff.mp h (k-2) (by omega))
  rwa [Nat.sub_add_cancel hl] at hj

theorem Verified.angle {z : Fin n → ℂ} (h : Verified n) (hc : nodesOK (circle n) n)
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z)
    (hd : Cone.alignment z (regular n) ≤ ((table n).D : ℝ))
    (he : Perimeter.V z 1 1 ≤ ((table n).U : ℝ))
    (hk : 2 ≤ k) (hk' : k < n / 2) (i : Fin n) :
    |(Cone.ratio z k i).arg| ≤ (angleCap n k : ℝ) :=
  (h.get hk hk').angle (by omega) (by omega) (by omega) hc ho hg hz hd he i

end Erdos1045.GridAngle.Ticks
