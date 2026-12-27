module

public import Diameter.Defs
public import Diameter.FrozenAlong
public import Diameter.RegularLine
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Diameter.BuildAfterStationaryOrientation

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (mean Free edgeReal)
open Erdos1045.Spectral (V)

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool}
  {θ φ : Fin (2*m) → ℝ} {v u : ZMod (2*m) → ℂ}

/-- Set the translation by making the free field zero at the first vertex. -/
structure Critical (s : Fin (2*m) → Bool) (θ : Fin (2*m) → ℝ) (v : ZMod (2*m) → ℂ) : Prop where
  period : ∀ i, θ (i + Word.half m) = θ i
  center : mean θ = 0
  angle : aS θ < 8 / ((2*m:ℕ):ℝ)
  free : Free v m
  size : √(V (edgeReal v)) < 5 / ((2*m:ℕ):ℝ)
  base : v 0 = 0
  stationary : ∀ η w, Line θ η v w →
    HasDerivAt (fun t => logObjective (offsets s θ η v w t)) 0 0

/-- The directional equations have at most one solution, with no feasibility condition
on the points between two putative solutions. -/
theorem Critical.unique (h : Critical s θ v) (k : Critical s φ u)
    (hn : 128 ≤ 2*m) (ha : Word.Anti s) : θ = φ ∧ v = u := by
  rcases normalized_line hn h.center h.period h.angle h.free h.size
      k.center k.period k.angle k.free k.size with
    ⟨ht, c, he⟩ | ⟨L, η, w, hl, ht, he, hz, hp, hw, hunit, hseg⟩
  · have hc := he 0
    rw [h.base, k.base, zero_add] at hc
    exact ⟨ht, funext fun i => by rw [he i, ← hc, add_zero]⟩
  · have l : Line θ η v w := ⟨h.period, hp, h.center, hz, h.free, hw, hunit⟩
    have l' : Line φ η u w := ⟨k.period, hp, k.center, hz, k.free, hw, hunit⟩
    let f := fun t => logObjective (offsets s θ η v w t)
    have hf : (fun t => logObjective (offsets s φ η u w t)) =
        (fun t => f (L + t)) := by
      funext t
      simp only [f, offsets, add_smul, ← add_assoc, ht, he]
    have hk := (k.stationary η w l').deriv
    rw [hf, deriv_comp_const_add, add_zero] at hk
    exact (l.separate hn ha hl hseg ((h.stationary η w l).deriv.trans hk.symm)).elim

/-- The point set prescribed by a solution of the directional equations. -/
def evaluated (s : Fin (2*m) → Bool) (θ : Fin (2*m) → ℝ) (v : ZMod (2*m) → ℂ) :
    Fin (2*m) → ℂ :=
  Tail.positions θ (EvenContact.solve s θ v) v ∘ ZMod.finEquiv (2*m)

abbrev Parameters (m : ℕ) := (Fin (2*m) → ℝ) × (ZMod (2*m) → ℂ)

def equations (m : ℕ) [NeZero m] (p : Parameters m) : Prop :=
  Critical (Word.canonical m) p.1 p.2

/-- A value formula using only the directional equations and the prescribed crossings. -/
def chartValue (m : ℕ) [NeZero m] : ℝ := by
  classical
  exact if h : ∃ p, equations m p then
    Δ (evaluated (Word.canonical m) (Classical.choose h).1 (Classical.choose h).2)
  else 0

end Erdos1045.Frozen
