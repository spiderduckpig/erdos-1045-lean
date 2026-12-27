module

public import Diameter.Defs
public import Diameter.SecantTicks

@[expose] public section

namespace Erdos1045.SecantMatrix.LogPair

open Secant.Price

/-- Three quadratic and two linear entries, in units of 10⁻¹³. -/
structure Coeff where
  r : ℤ
  q : ℤ
  t : ℤ
  dx : ℤ
  dy : ℤ

def Near (a : ℤ) (x : ℝ) : Prop := |10000000000000 * x - (a : ℝ)| ≤ 1

structure Coeff.Covers (a : Coeff) (z : ℂ) (L K : ℝ) : Prop where
  r : Near a.r (-L * z⁻¹.re * z⁻¹.re + K * z⁻¹.im * z⁻¹.im)
  q : Near a.q ((L + K) * z⁻¹.re * z⁻¹.im)
  t : Near a.t (K * z⁻¹.re * z⁻¹.re - L * z⁻¹.im * z⁻¹.im)
  dx : Near a.dx z⁻¹.re
  dy : Near a.dy (-z⁻¹.im)

def Safe (d : Tick) (l k : ℤ) : Prop :=
  168100000000000000000000000000000000 ≤ d.x * d.x + d.y * d.y ∧
    |l| + |k| ≤ 5000000000000000

instance (d : Tick) (l k : ℤ) : Decidable (Safe d l k) := by unfold Safe; infer_instance

def nearest (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

def record (d : Tick) (l k : ℤ) : Coeff :=
  let x := d.x
  let y := d.y
  let xx := x * x
  let yy := y * y
  let S := xx + yy
  let D := S * S
  ⟨nearest ((k * yy - l * xx) * 1000000000000000000000000000000000000) D,
   nearest ((-(l+k) * x * y) * 1000000000000000000000000000000000000) D,
   nearest ((k * xx - l * yy) * 1000000000000000000000000000000000000) D,
   nearest (x * 100000000000000000000000000000000) S,
   nearest (y * 100000000000000000000000000000000) S⟩

end Erdos1045.SecantMatrix.LogPair
