module

public import Diameter.Defs
public import Diameter.FrozenCoordinates
public import Diameter.WordContacts

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Word (cis matchDirection)
open Tail (grid radial transverse edgeReal edgeImag)
open Erdos1045.Spectral (w chord)
open Secant (diameter center)

variable {n m : ℕ} [NeZero n] [NeZero m]

def axis (i : Fin n) := regular n i * cis (π / n)

omit [NeZero n] in
theorem norm_axis (i : Fin n) : ‖axis i‖ = 1 := by
  rw [axis, norm_mul, norm_regular, cis_norm, mul_one]

theorem regular_step (i : Fin n) :
    regular n (i + 1) = regular n i * (cis (π / n) * cis (π / n)) := by
  have h := w_step (ZMod.finEquiv n i) 1
  rw [Nat.cast_one, Nat.cast_one, mul_one, ← map_one (ZMod.finEquiv n), ← map_add,
    Cone.w_finEquiv, Cone.w_finEquiv] at h
  exact h

theorem center_increment (C : ZMod n → ℂ) (i : Fin n) :
    C (ZMod.finEquiv n (i + 1)) - C (ZMod.finEquiv n i) =
      axis i * (eps n : ℂ) * ((Tail.radial C i : ℂ) + (transverse C i : ℂ) * Complex.I) := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  have he := w_step_diff (ZMod.finEquiv n i) 1
  rw [Nat.cast_one, Nat.cast_one, mul_one, Cone.w_finEquiv] at he
  rw [map_add, map_one, ← Tail.chord_mul, Cone.w_finEquiv, he]
  let Y := chord C 1 (ZMod.finEquiv n i)
  have hh : (n : ℂ) * Y * Complex.I =
      ((Tail.radial C i : ℂ) + (transverse C i : ℂ) * Complex.I) := by
    change (n : ℂ) * Y * Complex.I =
      ((-((n : ℝ) * Y.im) : ℝ) : ℂ) + (((n : ℝ) * Y.re : ℝ) : ℂ) * Complex.I
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [← hh, axis, eps]
  push_cast
  unfold Y
  field_simp

variable (z : Fin (2 * m) → ℂ) (s : Fin (2 * m) → Bool)

def data : Fields (2 * m) where
  word := s
  θ := matchDirection z
  q := Tail.radial (grid (center z))
  p := transverse (grid (center z))
  b i := (contact (2 * m) (if s i then 1 else -1) (Tail.radial (grid (center z)) i)
    (transverse (grid (center z)) i) (Tail.omegaField (matchDirection z) i)
    (midpoint (matchDirection z i) (matchDirection z (i + 1)))).arg

theorem center_diff (i : Fin (2 * m)) :
    center z (i + 1) - center z i = axis i * (eps (2 * m) : ℂ) *
      (((data z s).q i : ℂ) + ((data z s).p i : ℂ) * Complex.I) := by
  have h := center_increment (grid (center z)) i
  rw [grid_apply, grid_apply] at h
  exact h

theorem diameter_sum (hc : Word.Contacts s z) (i : Fin (2 * m)) :
    diameter z (i + 1) + diameter z i =
      axis i * cis ((data z s).h i) * (2 * (cos (applied (2 * m) ((data z s).ω i)) : ℂ)) := by
  rw [hc.diameter_eq, hc.diameter_eq, regular_step, turn_sum]
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [Fields.ω, data, Tail.omegaField, applied_omega hn]
  rfl

theorem diagonal_norms (hc : Word.Contacts s z) (hf : Feasible z) (i : Fin (2 * m)) :
    ‖diameter z (i + 1) + diameter z i +
      ((data z s).sign i : ℂ) * (center z (i + 1) - center z i)‖ = 2 ∧
    ‖diameter z (i + 1) + diameter z i -
      ((data z s).sign i : ℂ) * (center z (i + 1) - center z i)‖ ≤ 2 := by
  let x := diameter z (i + 1) + diameter z i
  let y := center z (i + 1) - center z i
  have h₁ : x + y = z (i + 1) - z (i + Word.half m) := by
    unfold x y diameter center
    ring
  have h₂ : x - y = z i - z (i + Word.half m + 1) := by
    unfold x y diameter center
    rw [add_right_comm i 1 (Word.half m)]
    ring
  have hh := hc.crossing i
  change ‖x + ((data z s).sign i : ℂ) * y‖ = 2 ∧ ‖x - ((data z s).sign i : ℂ) * y‖ ≤ 2
  cases h : s i
  · simp only [Word.crossing, h, Bool.false_eq_true, ite_false] at hh
    simp only [Fields.sign, data, h, Bool.false_eq_true, ite_false, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, h₁, h₂]
    exact ⟨hh, hf _ _⟩
  · simp only [Word.crossing, h, ite_true] at hh
    simp only [Fields.sign, data, h, ite_true, Complex.ofReal_one, one_mul, h₁, h₂]
    exact ⟨hh, hf _ _⟩

end Erdos1045.Frozen
