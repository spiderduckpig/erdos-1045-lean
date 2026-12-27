module

public import Diameter.Defs
public import Diameter.SecantRegular
public import Diameter.WordEdges

/-!
# Checking angular localization without inverse trigonometric functions

The principal arguments of the crossing directions can be used simultaneously
with both neighboring matching directions. The sum of the two allowed errors
is below π, ruling out a change by a whole turn.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]
  {s : Fin (2 * m) → Bool} {w z : Fin (2 * m) → ℂ} {u : Fin m → ℂ}
  {τ δ a₀ ε C v : ℝ}

theorem contacts_of_word (h : Word.Contacts s z) : Contacts z (Word.endpoints s) :=
  fun i ↦ (h _ _).mpr (Word.adj_endpoints s i)

theorem abs_of_cosine {a : ℝ} (ht : 0 ≤ τ) (ha : |a| ≤ π)
    (hc : cos τ ≤ cos a) : |a| ≤ τ := by
  by_contra! he
  have h := cos_lt_cos_of_nonneg_of_le_pi ht ha he
  rw [cos_abs] at h
  exact h.not_ge hc

theorem abs_sub_of_cosine {a b : ℝ} (ht : τ + δ < π) (hd : 0 ≤ δ)
    (ha : |a| ≤ τ) (hb : |b| ≤ π) (hc : cos δ ≤ cos (a - b)) : |a - b| ≤ δ := by
  by_cases h : |a - b| ≤ π
  · exact abs_of_cosine hd h hc
  have he := (abs_sub _ _).trans (add_le_add ha hb)
  have ht' : δ < 2 * π - |a - b| := by linarith only [ht, he]
  have h' := cos_lt_cos_of_nonneg_of_le_pi hd (by linarith only [h] :
    2 * π - |a - b| ≤ π) ht'
  rw [cos_two_pi_sub, cos_abs] at h'
  exact (h'.not_ge hc).elim

def matchAngle (w z : Fin (2 * m) → ℂ) (i : Fin m) : ℝ := (matched w z i).arg

def crossAngle (s : Fin (2 * m) → Bool) (u : Fin m → ℂ)
    (z : Fin (2 * m) → ℂ) (i : Fin m) : ℝ := (crossed s u z i).arg

/-- Rotation tests on the unit matching and crossing chords. -/
structure Rotations (s : Fin (2 * m) → Bool) (w : Fin (2 * m) → ℂ)
    (u : Fin m → ℂ) (z : Fin (2 * m) → ℂ) (τ δ : ℝ) : Prop where
  tau : 0 ≤ τ
  delta : 0 ≤ δ
  sum : τ + δ < π
  theta : ∀ i, cos τ ≤ (matched w z i).re
  left : ∀ i, cos δ ≤ (crossed s u z i * conj (matched w z i)).re
  right : ∀ i, cos δ ≤ (crossed s u z i * conj (matched w z (i + 1))).re

theorem Rotations.bound (H : Rotations s w u z τ δ) (F : Frame w u ε C)
    (hc : Contacts z (Word.endpoints s)) (i : Fin m) :
    |matchAngle w z i| ≤ τ := by
  have hh := H.theta i
  rw [(F.directions hc).match_re] at hh
  exact abs_of_cosine H.tau (Complex.abs_arg_le_pi _) hh

theorem Rotations.diff (H : Rotations s w u z τ δ) (F : Frame w u ε C)
    (hc : Contacts z (Word.endpoints s)) (i j : Fin m)
    (hij : cos δ ≤ (crossed s u z i * conj (matched w z j)).re) :
    |matchAngle w z j - crossAngle s u z i| ≤ δ := by
  have D := F.directions hc
  apply abs_sub_of_cosine H.sum H.delta (H.bound F hc j) (Complex.abs_arg_le_pi _)
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, D.cross_re, D.cross_im,
    D.match_re, D.match_im, Pi.zero_apply] at hij
  rw [matchAngle, cos_sub]
  linarith only [hij]

theorem Rotations.angles_zero (H : Rotations s w u z τ δ) (F : Frame w u ε C)
    (hc : Contacts z (Word.endpoints s)) (ht : τ < π / 2) :
    Angles τ δ 0 (matchAngle w z) 0 (crossAngle s u z) 0 := by
  refine ⟨ht, ?_, H.tau, H.bound F hc, ?_, ?_, ?_, ?_, ?_⟩
  · unfold slopeCap
    linarith only [H.sum]
  · simp
  · exact fun i ↦ H.diff F hc i i (H.left i)
  · exact fun i ↦ H.diff F hc i (i + 1) (H.right i)
  · simp
  · simp

theorem Rotations.angles {z₀ : Fin (2 * m) → ℂ} (H : Rotations s w u z τ δ)
    (H₀ : Rotations s w u z₀ a₀ a₀) (F : Frame w u ε C)
    (hc : Contacts z (Word.endpoints s)) (hc₀ : Contacts z₀ (Word.endpoints s))
    (ht : τ < π / 2) (href : a₀ ≤ τ) (hcap : τ + δ + 2 * a₀ < π) :
    Angles τ δ a₀ (matchAngle w z) (matchAngle w z₀)
      (crossAngle s u z) (crossAngle s u z₀) := by
  refine ⟨ht, ?_, href, H.bound F hc, H₀.bound F hc₀,
    fun i ↦ H.diff F hc i i (H.left i), fun i ↦ H.diff F hc i (i + 1) (H.right i),
    fun i ↦ H₀.diff F hc₀ i i (H₀.left i), fun i ↦ H₀.diff F hc₀ i (i + 1) (H₀.right i)⟩
  unfold slopeCap
  linarith only [hcap]

theorem reference_of_tangent (F : Frame w u ε C) (hc : Contacts z (Word.endpoints s))
    (hv : 0 ≤ v) (he : energy gridWeight (tangent w z) ≤ 2 * v ^ 2) :
    Reference v (matchAngle w z) := by
  refine ⟨hv, ?_⟩
  have hh : (fun i ↦ sin (matchAngle w z i)) = tangent w z :=
    funext fun i ↦ ((F.directions hc).match_im i).symm
  rwa [hh]

/-- The candidate optimizer's inputs from localization, before the word
or polynomial comparison is used. -/
structure Localized (s : Fin (2 * m) → Bool) (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ)
    (z : Fin (2 * m) → ℂ) (τ δ : ℝ) (B U : Fin (2 * m) → Fin (2 * m) → ℝ) : Prop where
  gauges : Gauges w z
  contacts : Contacts z (Word.endpoints s)
  caps : ChordCaps w z B U
  rotations : Rotations s w u z τ δ
  tau : τ < π / 2

end Erdos1045.Secant
