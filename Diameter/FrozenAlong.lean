module

public import Diameter.Defs
public import Diameter.FrozenSolved
public import Diameter.FrozenLogBound
public import Diameter.EvenContactAnti
public import Diameter.TailCurveFinal
public import Diameter.RegularLineCore
import Diameter.BuildAfterGraphCornerNorm

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (mean edgeReal Free)
open Erdos1045.Spectral (V)
open EvenContact (solve line_smooth)

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool}
  {θ η : Fin (2*m) → ℝ} {v w : ZMod (2*m) → ℂ} {x : ℝ}

def offsets (s : Fin (2*m) → Bool) (θ η : Fin (2*m) → ℝ)
    (v w : ZMod (2*m) → ℂ) (t : ℝ) : Tail.Pair (2*m) → ℂ :=
  Tail.delta (θ + t • η) (solve s (θ + t • η) (v + t • w)) (v + t • w)

/-- A normalized direction in the mean-zero, half-periodic contact chart. -/
structure Line (θ η : Fin (2*m) → ℝ) (v w : ZMod (2*m) → ℂ) : Prop where
  period : ∀ i, θ (i + Word.half m) = θ i
  tangent : ∀ i, η (i + Word.half m) = η i
  center : mean θ = 0
  zero : mean η = 0
  free : Free v m
  velocity : Free w m
  unit : aS η ^ 2 + (√(V (edgeReal w))) ^ 2 = 1

namespace Line

variable (l : Line θ η v w)
include l

theorem half (t : ℝ) : Tail.Half (θ + t • η) m :=
  Tail.half_word_iff.mpr (periodic_add_smul l.period l.tangent t)

theorem data (hn : 128 ≤ 2*m) (hs : aS (θ + x • η) ≤ 8 / ((2*m:ℕ):ℝ))
    (hw : √(V (edgeReal (v + x • w))) ≤ 5 / ((2*m:ℕ):ℝ)) :
    EvenContact.Data m (θ + x • η) (v + x • w) := by
  refine chart_data hn (periodic_add_smul l.period l.tangent x) ?_ hs
    (l.free.add_smul l.velocity x) hw
  rw [Tail.mean_add_smul, l.center, l.zero, mul_zero, zero_add]

theorem bounds (hn : 128 ≤ 2*m) (ha : Word.Anti s)
    (hs : aS (θ + x • η) ≤ 8 / ((2*m:ℕ):ℝ))
    (hw : √(V (edgeReal (v + x • w))) ≤ 5 / ((2*m:ℕ):ℝ)) :
    Tail.CurveBounds (offsets s θ η v w) x := by
  let q := fun t : ℝ => solve s (θ + t • η) (v + t • w)
  have hd := l.data hn hs hw
  obtain ⟨h₁, h₂, h₃⟩ := solve_derivatives s hd (periodic_add_smul l.period l.tangent x)
    l.tangent l.zero hs l.velocity l.unit
  have hq := hd.eventually_anti (θ := fun t : ℝ => θ + t • η)
    (v := fun t : ℝ => v + t • w) (t := x) s ha (line_smooth θ η x) (line_smooth v w x)
    l.half (l.free.add_smul l.velocity)
  exact Tail.curve_final hn θ η q v w x l.period l.tangent l.center l.zero l.free l.velocity hs hw
    l.unit (hd.smooth_line s) hq (fun i => (hd.bound s i).le) h₁ h₂ h₃

/-- The log product can have at most one stationary endpoint on such a segment. -/
theorem separate (hn : 128 ≤ 2*m) (ha : Word.Anti s) {L : ℝ} (hl : 0 < L)
    (hs : ∀ t ∈ Set.Icc 0 L, aS (θ + t • η) < 8 / ((2*m:ℕ):ℝ) ∧
      √(V (edgeReal (v + t • w))) < 5 / ((2*m:ℕ):ℝ)) :
    deriv (fun t => logObjective (offsets s θ η v w t)) 0 ≠
    deriv (fun t => logObjective (offsets s θ η v w t)) L := by
  have hc (t) (ht : t ∈ Set.Icc 0 L) := l.bounds hn ha (hs t ht).1.le (hs t ht).2.le
  apply separate_stationary hl
  · exact fun t ht => (curve_deriv (hc t ht)).continuousWithinAt
  · exact fun t ht => (curve_negative (hc t (Set.Ioo_subset_Icc_self ht))).trans (by norm_num)

end Line

end Erdos1045.Frozen
