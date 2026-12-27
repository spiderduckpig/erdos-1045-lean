module

public import Diameter.StationaryDirections

/-! # Rational boxes for a verified root -/

@[expose] public section

noncomputable section

open Metric

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {Y : Input n} {x : State n}

def box (Y : Input n) (j : Idx n) : QI :=
  QI.around ((Y j : ℚ) / 10^48) (1 / 10^23)

def vertexBox (Y : Input n) (i : Fin n) : CQI :=
  ⟨box Y (.inl (i,false)), box Y (.inl (i,true))⟩

def weightBox (Y : Input n) (k : Fin n) : QI := box Y (.inr (.inl k))

theorem holds_box (hx : x ∈ closedBall (decode Y) radius) (j : Idx n) :
    (box Y j).Holds (x j) := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have h := (norm_le_pi_norm (x - decode Y) j).trans hx
  rw [box, QI.holds_around, Rat.cast_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
  rw [Real.norm_eq_abs] at h
  exact h

theorem holds_vertexBox (hx : x ∈ closedBall (decode Y) radius) (i : Fin n) :
    (vertexBox Y i).Holds (points x i) :=
  ⟨holds_box hx (.inl (i,false)), holds_box hx (.inl (i,true))⟩

theorem holds_weightBox (hx : x ∈ closedBall (decode Y) radius) (k : Fin n) :
    (weightBox Y k).Holds (weights x k) := holds_box hx (.inr (.inl k))

def checkPositive (Y : Input n) : Bool :=
  onFin fun k => decide (10^25 < L Y k)

theorem weights_positive (hx : x ∈ closedBall (decode Y) radius)
    (h : checkPositive Y = true) (k : Fin n) : 0 < weights x k := by
  have hi : 10^25 < L Y k := of_decide_eq_true (onFin_sound h k)
  refine (holds_weightBox hx k).pos ?_
  change (0:ℚ) < (L Y k : ℚ) / 10^48 - 1 / 10^23
  have h' : (10:ℚ)^25 < (L Y k : ℚ) := by exact_mod_cast hi
  linarith only [h']

end Erdos1045.Stationary.Grid
