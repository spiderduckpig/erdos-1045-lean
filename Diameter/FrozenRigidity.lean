module

public import Diameter.Defs
public import Diameter.FrozenAlong
public import Diameter.RegularLine
public import Diameter.WordRecover
public import Diameter.WordSolved
public import Diameter.WordAction

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (grid mean rephase rotated edgeReal Free Split)
open Word (Realization matchDirection)
open Secant (center)
open Erdos1045.Spectral (V)
open EvenContact (line_smooth)

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool}
  {θ η : Fin (2*m) → ℝ} {v w X u : ZMod (2*m) → ℂ}
  {x y : Fin (2*m) → ℂ} {a : ℝ}

def angleList (x : Fin (2*m) → ℂ) := rephase (matchDirection x)
def rotatedCenter (x : Fin (2*m) → ℂ) := rotated (matchDirection x) (grid (center x))

def InChart (x : Fin (2*m) → ℂ) : Prop :=
  ∃ X v, Split (rotatedCenter x) X v m ∧ mean (angleList x) = 0 ∧
    aS (angleList x) < 8 / ((2*m:ℕ):ℝ) ∧
    √(V (edgeReal v)) < 5 / ((2*m:ℕ):ℝ) ∧ ∀ i, |Tail.radial (rotatedCenter x) i| ≤ 1.8

theorem angle_period (x : Fin (2*m) → ℂ) (i : Fin (2*m)) :
    angleList x (i + Word.half m) = angleList x i := by
  simp only [angleList, rephase, Word.matchDirection_half]

/-- The only feasible perturbations needed for rigidity are local near the endpoints. -/
theorem Line.endpoint (l : Line θ η v w) (hn : 128 ≤ 2*m)
    (hx : Optimal x) (hr : Realization s x)
    (hθ : θ + a • η = angleList x) (hv : v + a • w = u)
    (hs : Split (rotatedCenter x) X u m)
    (hq : ∀ i, |Tail.radial (rotatedCenter x) i| ≤ 1.8)
    (hd : EvenContact.Data m (angleList x) u) :
    deriv (fun t => logObjective (offsets s θ η v w t)) a = 0 := by
  have hs' : Split (rotatedCenter x) X (v + a • w) m := hv.symm ▸ hs
  have hd' : EvenContact.Data m (θ + a • η) (v + a • w) := by rwa [hθ, hv]
  exact (Word.solved_localMax (θ := fun t : ℝ => θ + t • η) (v := fun t : ℝ => v + t • w)
    (a := a) hn hx hr.anti hr.contacts hθ hs' hq hd' (line_smooth θ η a)
    (line_smooth v w a) l.half (l.free.add_smul l.velocity)).deriv_eq_zero

/-- A fixed contact word has at most one maximizing realization in the chart. -/
theorem chart_unique (hn : 128 ≤ 2*m)
    (hx : Optimal x) (hrx : Realization s x) (hy : Optimal y) (hry : Realization s y)
    (hc : InChart x) (hd : InChart y) : x = y := by
  obtain ⟨X, v, hsx, hzx, hax, hwx, hqx⟩ := hc
  obtain ⟨Y, u, hsy, hzy, hay, hwy, hqy⟩ := hd
  have hv : Free v m := ⟨hsx.free, hsx.pure⟩
  have hu : Free u m := ⟨hsy.free, hsy.pure⟩
  have htx := chart_data hn (angle_period x) hzx hax.le hv hwx.le
  have hty := chart_data hn (angle_period y) hzy hay.le hu hwy.le
  rcases normalized_line hn hzx (angle_period x) hax hv hwx hzy (angle_period y) hay hu hwy with
    ⟨ht, he⟩ | ⟨L, η, w, hl, ht, he, hz, hp, hw, hunit, hseg⟩
  · exact hrx.gauge.eq_of_free hry.gauge hrx.contacts hry.contacts hsx hsy htx hty hqx hqy ht he
  · have l : Line (angleList x) η v w :=
      ⟨angle_period x, hp, hzx, hz, hv, hw, hunit⟩
    have h₀ := l.endpoint (a := 0) hn hx hrx (by simp) (by simp) hsx hqx htx
    have hL := l.endpoint (a := L) hn hy hry ht he hsy hqy hty
    exact (l.separate hn hrx.anti hl hseg (h₀.trans hL.symm)).elim

end Erdos1045.Frozen
