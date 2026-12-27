module

public import Diameter.Defs
public import Diameter.SecantFrame
public import Diameter.Secant
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Projecting the exact contact equations

A reference can either have genuine unit crossings, or have the regular
unit midpoint as an auxiliary crossing. In the latter case the unremoved
tangential center increment contributes an affine shift to one row.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

/-- The two lists of directions. The list `p` is zero at a unit crossing and
is the tangential center increment at the regular auxiliary reference. -/
structure Directions (s : Fin (2 * m) → Bool) (w : Fin (2 * m) → ℂ)
    (u : Fin m → ℂ) (ε : ℝ) (z : Fin (2 * m) → ℂ) (θ η p : Fin m → ℝ) : Prop where
  match_re : ∀ i, (matched w z i).re = cos (θ i)
  match_im : ∀ i, (matched w z i).im = sin (θ i)
  cross_re : ∀ i, (crossed s u z i).re = cos (η i)
  cross_im : ∀ i, (crossed s u z i).im = sin (η i) + sign s i * ε * p i / 2

variable {w z z₀ x : Fin (2 * m) → ℂ} {u : Fin m → ℂ} {ε C τ δ a₀ v : ℝ}
  {s : Fin (2 * m) → Bool} {θ θ₀ η η₀ p : Fin m → ℝ}

theorem Frame.cross_re (F : Frame w u ε C) (s : Fin (2 * m) → Bool)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    2 * (crossed s u x i).re =
      -C * (radial w x i + radial w x (i + 1)) -
      ε * (2 * (m : ℝ) / 2 * (tangent w x (i + 1) - tangent w x i)) +
      sign s i * ε * normal u ε x i := by
  have h := congrArg Complex.re (F.crossed_eq s x i)
  rw [two_mul] at h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im] at h
  unfold radial tangent normal
  linarith only [h]

theorem Frame.cross_im (F : Frame w u ε C) (s : Fin (2 * m) → Bool)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    2 * (crossed s u x i).im =
      C * (tangent w x i + tangent w x (i + 1)) -
      ε * (2 * (m : ℝ) / 2 * (radial w x (i + 1) - radial w x i)) +
      sign s i * ε * transverse u ε x i := by
  have h := congrArg Complex.im (F.crossed_eq s x i)
  rw [two_mul] at h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im] at h
  unfold radial tangent transverse
  linarith only [h]

theorem Frame.norm_matched (F : Frame w u ε C)
    (hc : Contacts z (Word.endpoints s)) (i : Fin m) : ‖matched w z i‖ = 1 := by
  have h := hc (slot i)
  rw [chord, Word.endpoints, slot_val, ite_eq_left i.isLt] at h
  rw [matched, norm_mul, Complex.norm_conj, F.unit, mul_one, diameter, norm_div, h]
  norm_num

theorem Frame.norm_crossed (F : Frame w u ε C)
    (hc : Contacts z (Word.endpoints s)) (i : Fin m) : ‖crossed s u z i‖ = 1 := by
  have h := hc (slot i + Word.half m)
  have hi : ¬(slot i + Word.half m).val < m := by
    rw [Word.val_add_half, slot_val, ite_eq_left i.isLt]
    omega
  simp only [chord, Word.endpoints, ite_eq_right hi, Word.add_half_twice] at h
  unfold crossed
  dsimp only
  rw [norm_mul, Complex.norm_conj, F.mid, mul_one, norm_div, h]
  norm_num

/-- The principal deviations are always valid for a configuration which
satisfies the indicated contacts. -/
theorem Frame.directions (F : Frame w u ε C) (hc : Contacts z (Word.endpoints s)) :
    Directions s w u ε z (fun i ↦ (matched w z i).arg) (fun i ↦ (crossed s u z i).arg) 0 := by
  constructor
  · intro i
    simpa only [F.norm_matched hc, one_mul] using (Complex.norm_mul_cos_arg (matched w z i)).symm
  · intro i
    simpa only [F.norm_matched hc, one_mul] using (Complex.norm_mul_sin_arg (matched w z i)).symm
  · intro i
    simpa only [F.norm_crossed hc, one_mul] using (Complex.norm_mul_cos_arg (crossed s u z i)).symm
  · intro i
    simpa only [F.norm_crossed hc, one_mul, Pi.zero_apply, mul_zero, zero_div, add_zero] using
      (Complex.norm_mul_sin_arg (crossed s u z i)).symm

/-- A mean-centered regular matching with the prescribed center-normal
increments needs no unit-crossing hypothesis. -/
theorem Frame.auxiliary (F : Frame w u ε C) (hm : ∀ i, matched w z₀ i = 1)
    (hq : ∀ i, sign s i * ε * normal u ε z₀ i = 2 * (1 - C)) :
    Directions s w u ε z₀ 0 0 (transverse u ε z₀) := by
  constructor
  · simp [hm]
  · simp [hm]
  · intro i
    have h := F.cross_re s z₀ i
    simp only [radial, tangent, hm, Complex.one_re, Complex.one_im, hq] at h
    rw [Pi.zero_apply, Real.cos_zero]
    linarith only [h]
  · intro i
    have h := F.cross_im s z₀ i
    simp only [radial, tangent, hm, Complex.one_re, Complex.one_im] at h
    rw [Pi.zero_apply, Real.sin_zero]
    linarith only [h]

theorem Directions.radial_sub (H : Directions s w u ε z θ η 0)
    (H₀ : Directions s w u ε z₀ θ₀ η₀ p) (i : Fin m) :
    radial w (z - z₀) i = cos (θ₀ i) - cos (θ i) := by
  rw [radial, matched_sub, Complex.sub_re, H.match_re, H₀.match_re, neg_sub]

theorem Directions.tangent_sub (H : Directions s w u ε z θ η 0)
    (H₀ : Directions s w u ε z₀ θ₀ η₀ p) (i : Fin m) :
    tangent w (z - z₀) i = sin (θ i) - sin (θ₀ i) := by
  rw [tangent, matched_sub, Complex.sub_im, H.match_im, H₀.match_im]

/-- Both projection equations including the reference shift. -/
theorem Directions.project (H : Directions s w u ε z θ η 0)
    (H₀ : Directions s w u ε z₀ θ₀ η₀ p) (F : Frame w u ε C) (i : Fin m) :
    let x := z - z₀
    Projection (2 * m) ε C (sign s i) (radial w x i) (radial w x (i + 1))
      (tangent w x i) (tangent w x (i + 1)) (normal u ε x i)
      (p i + transverse u ε x i) (η i) (η₀ i) := by
  constructor
  · have h := F.cross_re s (z - z₀) i
    rwa [crossed_sub, Complex.sub_re, H.cross_re, H₀.cross_re] at h
  · have h := F.cross_im s (z - z₀) i
    rw [crossed_sub, Complex.sub_im, H.cross_im, H₀.cross_im, Pi.zero_apply] at h
    linarith only [h]

/-- Direct sector bound on the coordinates of the actual displacement. -/
theorem Directions.sector_nonneg (H : Directions s w u ε z θ η 0)
    (H₀ : Directions s w u ε z₀ θ₀ η₀ p) (F : Frame w u ε C)
    (G : Gauges w (z - z₀)) (A : Angles τ δ a₀ θ θ₀ η η₀) (V : Reference v θ₀) :
    let x := z - z₀
    0 ≤ sectorTerm τ δ a₀ ε C v (sign s) (radial w x) (tangent w x)
      (normal u ε x) (fun i ↦ p i + transverse u ε x i) :=
  A.sector_nonneg V F.eps F.cosine (sign_sq s) (H.radial_sub H₀)
    (H.tangent_sub H₀) (G.tangent_zero F) (H.project H₀ F)

end Erdos1045.Secant
