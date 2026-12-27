module

public import Diameter.Frozen
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Rat.Cast.Lemmas
import Diameter.BuildAfterFourierJointCheck

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Frozen

/-- Coefficients of a quadratic in two nonnegative variables and two
quantities bounded by affine functions of those variables. -/
structure Form (α : Type) where
  A : α
  B : α
  C : α
  r : α
  s : α
  t : α
  a : α
  b : α
  c : α
  D : α
  Y : α
  Z : α
  X : α
  E : α
  F : α
  G : α

namespace Form

variable {α : Type} [CommRing α] (p : Form α)

def aa := p.A - p.C*p.r^2 - p.E - p.F*p.a - p.G*p.a^2
def bb := p.B - p.C*p.s^2 - p.G*p.b^2
def cc := 2*p.C*p.r*p.s + p.F*p.b + 2*p.G*p.a*p.b
def yy := p.Y + p.X*p.r + 2*p.C*p.r*p.t + p.F*p.c + 2*p.G*p.a*p.c
def zz := p.Z + p.X*p.s + 2*p.C*p.s*p.t + 2*p.G*p.b*p.c
def dd := p.D + p.X*p.t + p.C*p.t^2 + p.G*p.c^2
def determinant := 4*p.aa*p.bb - p.cc^2
def high := p.dd*p.determinant + p.bb*p.yy^2 + p.cc*p.yy*p.zz + p.aa*p.zz^2

def eval (y z u v : α) :=
  -p.A*y^2 - p.B*z^2 + p.C*u^2 + p.D + p.Y*y + p.Z*z + p.X*u +
  p.E*y^2 + p.F*y*v + p.G*v^2

def cast (q : Form ℚ) : Form ℝ :=
  ⟨q.A,q.B,q.C,q.r,q.s,q.t,q.a,q.b,q.c,q.D,q.Y,q.Z,q.X,q.E,q.F,q.G⟩

def test (q : Form ℚ) (w : ℚ) : Bool :=
  decide (0 < q.bb ∧ 0 < q.determinant ∧ q.high < q.determinant*w)

structure Pass (q : Form ℝ) (w : ℝ) : Prop where
  b : 0 < q.bb
  det : 0 < q.determinant
  top : q.high < q.determinant*w

theorem sound {q : Form ℚ} {w : ℚ} (h : test q w = true) : q.cast.Pass w := by
  obtain ⟨hb,hd,ht⟩ := of_decide_eq_true h
  constructor
  · simpa only [cast, bb, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_zero]
      using (Rat.cast_lt (K := ℝ)).mpr hb
  · simpa only [cast, determinant, aa, bb, cc, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_zero, Rat.cast_add, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hd
  · simpa only [cast, high, determinant, aa, bb, cc, yy, zz, dd,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_ofNat]
      using (Rat.cast_lt (K := ℝ)).mpr ht

theorem Pass.bound {q : Form ℝ} {w : ℝ} (h : q.Pass w)
    {y z u v : ℝ} (hC : 0 ≤ q.C) (hX : 0 ≤ q.X) (hF : 0 ≤ q.F) (hG : 0 ≤ q.G)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ q.r*y + q.s*z + q.t) (hv' : v ≤ q.a*y + q.b*z + q.c) :
    q.eval y z u v < w := by
  have he : q.eval y z (q.r*y + q.s*z + q.t) (q.a*y + q.b*z + q.c) =
      form q.aa q.bb q.cc q.yy q.zz q.dd y z := by
    unfold eval form aa bb cc yy zz dd
    ring
  have hh : q.eval y z u v ≤ q.eval y z (q.r*y + q.s*z + q.t) (q.a*y + q.b*z + q.c) := by
    unfold eval
    gcongr
  exact (hh.trans_eq he).trans_lt (form_lt h.b h.det h.top)

end Form
end Erdos1045.Filters
