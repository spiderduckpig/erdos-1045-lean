module

public import Diameter.Defs
public import Diameter.TailParity
public import Diameter.TailCurveDefs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

open scoped Fin.CommRing

variable {n m : ℕ} [NeZero n] {θ : Fin n → ℝ} {x : ℝ}

theorem half_grid_iff : Half θ m ↔ ∀ i, grid θ (i+m) = grid θ i := by
  constructor
  · intro h i
    rw [grid, grid, map_add, map_natCast]
    exact h _
  · intro h i
    simpa only [← map_natCast (ZMod.finEquiv n) m, ← map_add, grid_apply] using
      h (ZMod.finEquiv n i)

theorem half_word_iff {m : ℕ} [NeZero m] {θ : Fin (2*m) → ℝ} :
    Half θ m ↔ ∀ i, θ (i + Word.half m) = θ i := by
  have h : (m : Fin (2*m)) = Word.half m := by
    apply (ZMod.finEquiv (2*m)).injective
    rw [map_natCast, ← finEquiv_cast (Word.half m), Word.val_half]
  unfold Half
  rw [h]

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a : E}

theorem line_derivative (v u : E) (x : ℝ) :
    HasDerivAt (fun t : ℝ => v + t • u) u x := by
  simpa only [zero_add, one_smul] using
    (hasDerivAt_const x v).fun_add ((hasDerivAt_id' x).smul_const u)

theorem linear_derivative (T : E →L[ℝ] F) (h : HasDerivAt f a x) :
    HasDerivAt (fun t => T (f t)) (T a) x :=
  T.hasFDerivAt.comp_hasDerivAt x h

theorem slope_near (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, HasDerivAt f (deriv f y) y :=
  (h.eventually (by simp)).mono fun _ hy => (hy.differentiableAt (by norm_num)).hasDerivAt

theorem slope_slope (h : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have h₁ : ContDiffAt ℝ 1 (deriv f) x := h.derivWithin (by norm_num)
  exact h₁.differentiableAt_one.hasDerivAt

end Calculus

variable {q : ℝ → Fin n → ℝ} {A : ℝ → Pair n → ℂ}

theorem invariant_deriv (h : ∀ᶠ y in 𝓝 x, Invariant (A y) m)
    (h' : HasDerivAt A (deriv A x) x) : Invariant (deriv A x) m := by
  intro i
  have h₁ := hasDerivAt_pi.mp h' (pairShift m i)
  have h₂ := hasDerivAt_pi.mp h' i
  exact h₁.unique (h₂.congr_of_eventuallyEq (h.mono fun _ hy => hy i))

theorem anti_deriv (h : ∀ᶠ y in 𝓝 x, AntiField (q y) m)
    (h' : HasDerivAt q (deriv q x) x) : AntiField (deriv q x) m := by
  intro i
  have h₁ := hasDerivAt_pi.mp h' ((ZMod.finEquiv n).symm (i + m))
  have h₂ := (hasDerivAt_pi.mp h' ((ZMod.finEquiv n).symm i)).neg
  exact h₁.unique (h₂.congr_of_eventuallyEq (h.mono fun _ hy => hy i))

theorem anti_velocity (h : ∀ᶠ y in 𝓝 x, AntiField (q y) m) (hq : ContDiffAt ℝ 2 q x) :
    AntiField (deriv q x) m ∧ AntiField (deriv (deriv q) x) m := by
  have h₁ : ∀ᶠ y in 𝓝 x, AntiField (deriv q y) m :=
    (h.eventually_nhds.and (slope_near hq)).mono fun _ hy => anti_deriv hy.1 hy.2
  exact ⟨h₁.self_of_nhds, anti_deriv h₁ (slope_slope hq)⟩

theorem free_curve_deriv (v u : ZMod n → ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => transverse (v + t • u)) (transverse u) x :=
  linear_derivative (transverseL n) (line_derivative v u x)

theorem free_curve_second (v u : ZMod n → ℂ) (x : ℝ) :
    deriv (deriv (fun t : ℝ => Box.V (transverse (v + t • u)))) x =
      2 * Box.V (transverse u) := by
  have h : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t : ℝ => transverse (v + t • u))
      ((fun _ : ℝ => transverse u) y) y :=
    Filter.Eventually.of_forall (free_curve_deriv v u)
  rw [V_second h (hasDerivAt_const x _)]
  simp [modelBend, modelSlope, Box.pair]

end Erdos1045.Tail
