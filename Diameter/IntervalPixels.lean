module

public import Diameter.Defs
public import Diameter.IntervalComplex
public import Diameter.IntervalSupport
public import Mathlib.Tactic.LinearCombination
import Diameter.BuildGroup0172

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

open Real
open scoped ComplexConjugate

def S : ℕ := 10^9

theorem pos : (0 : ℝ) < S := by norm_num [S]

structure Cell where
  x : ℤ
  y : ℤ

def Near (p : ℤ) (x : ℝ) : Prop := (p : ℝ) - 1 ≤ x * S ∧ x * S ≤ (p : ℝ) + 1

def Cell.Holds (p : Cell) (z : ℂ) : Prop := Near p.x z.re ∧ Near p.y z.im

def Cell.box (p : Cell) : CQI :=
  ⟨⟨((p.x : ℚ)-1) / S, ((p.x : ℚ)+1) / S⟩,
    ⟨((p.y : ℚ)-1) / S, ((p.y : ℚ)+1) / S⟩⟩

theorem Cell.Holds.box {p : Cell} {z : ℂ} (hp : p.Holds z) : p.box.Holds z := by
  simpa only [Cell.box, CQI.Holds, QI.Holds, Cell.Holds, Near, Rat.cast_div, Rat.cast_add,
    Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_one, div_le_iff₀ pos, le_div_iff₀ pos]
    using hp

/-- For an interval coefficient [l,h] and a unit coordinate x tracked
within one integer tick, bound the product in squared ticks. -/
def productHi (l h p : ℤ) : ℤ := l * p + |l| + (h - l) * S

theorem productHi_sound {a : QI} {x y : ℝ} {p : ℤ} (ha : a.Holds x)
    (hp : Near p y) (hy : y ≤ 1) :
    x * y * (S : ℝ)^2 ≤ (productHi (a.floorLo S) (a.ceilHi S) p : ℝ) := by
  obtain ⟨hl, hu⟩ := ha.scaled S
  have hv : ((a.floorLo S : ℤ) : ℝ) * (y * S - (p : ℝ)) ≤ |(a.floorLo S : ℝ)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith only [hp.1], by linarith only [hp.2]⟩) (abs_nonneg _)).trans_eq (mul_one _)
  have hw := (mul_le_mul_of_nonneg_left
    (show y * S ≤ (S : ℝ) by simpa using mul_le_mul_of_nonneg_right hy pos.le)
    (sub_nonneg.mpr hl)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub hu (le_refl (a.floorLo S : ℝ))) pos.le)
  unfold productHi
  push_cast
  linarith only [hv, hw]

/-- A linear function of a unit complex number, scaled for integer evaluation. -/
structure Plane where
  a : ℤ
  bLo : ℤ
  bHi : ℤ
  cLo : ℤ
  cHi : ℤ

def plane (a b c : QI) : Plane :=
  ⟨a.ceilHi S, b.floorLo S, b.ceilHi S, c.floorLo S, c.ceilHi S⟩

def Plane.atCell (f : Plane) (p : Cell) : ℤ :=
  f.a * S + productHi f.bLo f.bHi p.x + productHi f.cLo f.cHi p.y

theorem plane_sound {a b c : QI} {A B C : ℝ} {p : Cell} {z : ℂ}
    (ha : a.Holds A) (hb : b.Holds B) (hc : c.Holds C) (hp : p.Holds z) (hz : ‖z‖ = 1) :
    (A + B * z.re + C * z.im) * (S : ℝ)^2 ≤ ((plane a b c).atCell p : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_right (ha.scaled S).2 pos.le
  have h₂ := productHi_sound hb hp.1 ((Complex.re_le_norm z).trans_eq hz)
  have h₃ := productHi_sound hc hp.2 ((Complex.im_le_norm z).trans_eq hz)
  simp only [plane, Plane.atCell, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linarith only [h₁, h₂, h₃]

def squarePlane (u v : CQI) : Plane :=
  let w := u * v.conj
  plane (u.normSq + v.normSq) (w.re.scale 2) (w.im.scale (-2))

theorem squarePlane_sound {u v : CQI} {x y z : ℂ} {p : Cell}
    (hu : u.Holds x) (hv : v.Holds y) (hp : p.Holds z) (hz : ‖z‖ = 1) :
    ‖x * z + y‖^2 * (S : ℝ)^2 ≤ ((squarePlane u v).atCell p : ℝ) := by
  have hw := hu.mul hv.conj
  have hh := plane_sound (hu.sq_norm.add hv.sq_norm) (hw.1.scale 2) (hw.2.scale (-2)) hp hz
  rw [Rat.cast_neg, Rat.cast_ofNat] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  have hz' : ‖z‖^2 = 1 := by rw [hz, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hz' ⊢
  linear_combination (x.re^2 + x.im^2) * hz'

def ceilRoot (a : ℤ) : ℤ := (a.toNat.sqrt : ℤ) + 1

theorem ceilRoot_sound {a : ℤ} {x : ℝ} (h : x^2 * (S : ℝ)^2 ≤ (a : ℝ)) :
    x ≤ (ceilRoot a : ℝ) / S := by
  have h₁ : (a : ℝ) ≤ (a.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat a
  have h₂ : (a.toNat : ℝ) ≤ (ceilRoot a : ℝ)^2 := by
    unfold ceilRoot
    exact_mod_cast (Nat.lt_succ_sqrt' a.toNat).le
  rw [le_div_iff₀ pos]
  refine le_of_sq_le_sq ?_ (by unfold ceilRoot; positivity)
  rw [mul_pow]
  exact h.trans (h₁.trans h₂)

end Erdos1045.GridAngle.Ticks
