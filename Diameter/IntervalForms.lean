module

public import Diameter.Defs
public import Diameter.IntervalNodeData
import Diameter.BuildAfterWordCheckAngles

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

open Real Cone Finset
open scoped ComplexConjugate Fin.NatCast

def num (a : ℕ) : ℚ := (a : ℚ)/S

def one : CQI := CQI.point 1 0

def denom (n k : ℕ) : CQI := (node (circle n) k).box - one

def base (n k : ℕ) : CQI := ((denom n 1 / denom n k).round S)

def orient (v : Bool) (x : CQI) : CQI := if v then x.conj else x

def aim (b : ℚ) : CQI :=
  ((CQI.cis (QI.point b) 16).conj).round S

def weight (n k : ℕ) (flag : Bool) : ℚ :=
  (if flag then 1 else 0) - k / (n : ℚ)

structure Input where
  D : ℚ
  U : ℚ
  b : ℚ
  shift : ℕ

def vec (n k : ℕ) (r : Input) (v flag : Bool) : CQI :=
  ((aim (r.b) * orient v (base n k)).scale (QI.point (weight n k flag))).round S

def offset (r : Input) (n : ℕ) : CQI :=
  ((aim (r.b)).scale (QI.point (-(1/(n : ℚ)))) + CQI.point 0 (num (r.shift))).round S

def form (n k : ℕ) (r : Input) (v flag : Bool) : Plane := squarePlane (vec n k r v flag) (offset r n)

def tick (n k : ℕ) (r : Input) (v : Bool) (j : ℕ) : ℤ :=
  let g := (node (circle n) j).flip v
  let x := if j < k then (form n k r v true).atCell g else (form n k r v false).atCell g
  ceilRoot x - r.shift

theorem S_pos : 0 < S := by decide

theorem one_holds : one.Holds 1 := by
  simpa only [one, CQI.Holds, Complex.one_re, Complex.one_im, Rat.cast_one, Rat.cast_zero] using CQI.holds_point 1 0

theorem aim_holds (b : ℚ) : (aim b).Holds (turn (b : ℝ)) := by
  have h := ((CQI.holds_cis (QI.holds_point b) 16).conj).round S S_pos
  simpa only [aim, CQI.Holds, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, turn] using h

variable {n k : ℕ} [NeZero n] {v : Bool} {c : CQI} {x : ℂ}

theorem orient_holds (h : c.Holds x) (v : Bool) :
    (orient v c).Holds (flip v x) := by
  cases v
  · exact h
  · exact h.conj

theorem base_holds (hn : 2 ≤ n) (hk : k < n) (hc : nodesOK (circle n) n)
    (hd : (denom n k).normSq.Away) : (base n k).Holds (basis n k) := by
  have h₁ := (hc.box (by omega : 1 < n)).sub one_holds
  have h₂ := (hc.box hk).sub one_holds
  rw [Nat.cast_one] at h₁
  exact (h₁.div h₂ hd).round S S_pos

theorem tick_bound (r : Input) (hn : 2 ≤ n) (hk : k < n) (hc : nodesOK (circle n) n)
    (hd : (denom n k).normSq.Away) (v : Bool) (j : Fin n) :
    price (num (r.shift) : ℝ) (priceCoeff k (r.b) v j) ≤
      (tick n k r v j.val : ℝ) / S := by
  let q := aim_holds (r.b)
  have h₁ := ((q.mul (orient_holds (base_holds hn hk hc hd) v)).scale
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
  have hif : tick n k r v j.val =
      ceilRoot ((form n k r v (decide (j.val < k))).atCell ((node (circle n) j.val).flip v))
        - r.shift := by
    by_cases hh : j.val < k <;> simp [tick, hh]
  rw [hif]
  unfold form vec offset
  rw [Int.cast_sub, Int.cast_natCast, sub_div, price]
  have hr : (num (r.shift) : ℝ) = (r.shift : ℝ) / S := by
    rw [num, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rw [← hr, sub_le_sub_iff_right]
  refine le_trans (le_of_eq ?_) h₃
  congr 1
  unfold priceCoeff weight
  by_cases hh : j.val < k <;> simp [hh] <;> ring

end Erdos1045.GridAngle.Ticks
