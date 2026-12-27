module

public import Diameter.Stationary
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # The diameter-constrained stationary system in real coordinates -/

@[expose] public section

noncomputable section

open Complex Matrix Metric
open scoped ComplexConjugate

namespace Erdos1045.Stationary

/-- Vertex coordinates, contact multipliers and three gauge multipliers. -/
abbrev Idx (n : ℕ) := (Fin n × Bool) ⊕ Fin n ⊕ Fin 3
abbrev State (n : ℕ) := Idx n → ℝ
abbrev Edges (n : ℕ) := Fin n → Fin n × Fin n

variable {n : ℕ}

def coord (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

def pack (z : Fin n → ℂ) (l : Fin n → ℝ) (g : Fin 3 → ℝ) : State n :=
  Sum.elim (fun p => coord (z p.1) p.2) (Sum.elim l g)

def points (y : State n) (i : Fin n) : ℂ :=
  ⟨y (.inl (i, false)), y (.inl (i, true))⟩

def weights (y : State n) (i : Fin n) : ℝ := y (.inr (.inl i))

def gauges (y : State n) (i : Fin 3) : ℝ := y (.inr (.inr i))

@[simp] theorem points_pack (z : Fin n → ℂ) (l : Fin n → ℝ) (g : Fin 3 → ℝ) :
    points (pack z l g) = z := rfl

@[simp] theorem weights_pack (z : Fin n → ℂ) (l : Fin n → ℝ) (g : Fin 3 → ℝ) :
    weights (pack z l g) = l := rfl

@[simp] theorem gauges_pack (z : Fin n → ℂ) (l : Fin n → ℝ) (g : Fin 3 → ℝ) :
    gauges (pack z l g) = g := rfl

@[simp] theorem pack_unpack (y : State n) : pack (points y) (weights y) (gauges y) = y := by
  funext i
  rcases i with ⟨i, _ | _⟩ | (i | i) <;> rfl

@[simp] theorem points_sub (x y : State n) (i : Fin n) :
    points (x - y) i = points x i - points y i := rfl

@[simp] theorem weights_sub (x y : State n) (i : Fin n) :
    weights (x - y) i = weights x i - weights y i := rfl

@[simp] theorem gauges_sub (x y : State n) (i : Fin 3) :
    gauges (x - y) i = gauges x i - gauges y i := rfl

/-- Signed endpoint force. -/
def scatter (e : Fin n × Fin n) (v : ℂ) (i : Fin n) : ℂ :=
  (if i = e.1 then v else 0) - (if i = e.2 then v else 0)

def chord (z : Fin n → ℂ) (e : Fin n × Fin n) : ℂ := z e.1 - z e.2

def frame (w : Fin n → ℂ) (k : Fin 3) (i : Fin n) : ℂ :=
  if k = 0 then 1 else if k = 1 then I else I * w i

def gaugeRow (w z : Fin n → ℂ) (k : Fin 3) : ℝ :=
  -∑ i, (z i * conj (frame w k i)).re

def gaugeForce (w : Fin n → ℂ) (g : Fin 3 → ℝ) (i : Fin n) : ℂ :=
  ∑ k, (g k : ℂ) * frame w k i

def logForce (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j, conj (2 / (z i - z j))

def contactForce (e : Edges n) (z : Fin n → ℂ) (l : Fin n → ℝ) (i : Fin n) : ℂ :=
  ∑ k, scatter (e k) ((l k : ℂ) * chord z (e k) / 2) i

def force (e : Edges n) (w : Fin n → ℂ) (y : State n) (i : Fin n) : ℂ :=
  logForce (points y) i - contactForce e (points y) (weights y) i -
    gaugeForce w (gauges y) i

/-- Stationarity, squared diameter equations, translation and rotation gauges. -/
def kkt (e : Edges n) (w : Fin n → ℂ) (y : State n) : State n :=
  pack (force e w y) (fun k => 1 - ‖chord (points y) (e k)‖ ^ 2 / 4) (gaugeRow w (points y))

/-- The first variation of the log force, expressed by reciprocal squares. -/
def dlogForce (z v : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j, conj (-2 * (v i - v j) / (z i - z j) ^ 2)

def dforce (e : Edges n) (w : Fin n → ℂ) (c v : State n) (i : Fin n) : ℂ :=
  dlogForce (points c) (points v) i -
    (contactForce e (points v) (weights c) i + contactForce e (points c) (weights v) i) -
    gaugeForce w (gauges v) i

def dkkt (e : Edges n) (w : Fin n → ℂ) (c v : State n) : State n :=
  pack (dforce e w c v)
    (fun k => -(chord (points v) (e k) * conj (chord (points c) (e k))).re / 2)
    (gaugeRow w (points v))

end Erdos1045.Stationary
