module

public import Diameter.Defs
public import Diameter.FrozenCritical
public import Diameter.FrozenRigidity

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset
open Tail (edgeReal edgeImag Split Free)
open Erdos1045.Spectral (V chord)

variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero m] in
theorem rebase_split {C X v : ZMod n → ℂ} (hs : Split C X v m) :
    ∃ Y u, Split C Y u m ∧ u 0 = 0 ∧ edgeReal u = edgeReal v := by
  refine ⟨fun i => X i + v 0, fun i => v i - v 0, ?_, sub_self _, ?_⟩
  · constructor
    · exact fun i => congrArg (· + v 0) (hs.forced i)
    · exact fun i => congrArg (· - v 0) (hs.free i)
    · intro i
      rw [hs.total]
      abel
    · intro l hl hl'
      have he : edgeReal (fun i => X i + v 0) = edgeReal X := by
        funext i
        simp only [edgeReal, chord, add_sub_add_right_eq_sub]
      rw [he]
      exact hs.interior l hl hl'
    · intro i
      simpa only [edgeImag, chord, sub_sub_sub_cancel_right] using hs.pure i
  · funext i
    simp only [edgeReal, chord, sub_sub_sub_cancel_right]

theorem objective_diff {D : ℝ → Tail.Pair n → ℂ} {t : ℝ} (h : Tail.CurveBounds D t) :
    DifferentiableAt ℝ (fun x => logObjective (D x)) t := by
  have hd := hasDerivAt_pi.mp (h.smooth.differentiableAt (by decide)).hasDerivAt
  have hp : HasDerivAt (fun x => logObjective (D x))
      (∑ i, logSpeed (D t i) (deriv D t i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact deriv_log_norm ((hd i).const_add 1) (curve_nonzero h i)
  exact hp.differentiableAt

variable {x : Fin (2*m) → ℂ} {s : Fin (2*m) → Bool}

/-- Every maximizing realization in the chart produces an actual root of the equations.
The evaluated points have the same distance matrix, including the labels. -/
theorem chart_root (hn : 128 ≤ 2*m) (hx : Optimal x) (hr : Word.Realization s x)
    (hc : InChart x) :
    ∃ θ v, Critical s θ v ∧ Word.SameDistances x (evaluated s θ v) := by
  obtain ⟨_, _, hs, hz, ha, hw, hq⟩ := hc
  obtain ⟨X, v, hs', hb, he⟩ := rebase_split hs
  have hv : Free v m := ⟨hs'.free, hs'.pure⟩
  have hu : √(V (edgeReal v)) < 5 / ((2*m:ℕ):ℝ) := by rwa [he]
  have hd := chart_data hn (angle_period x) hz ha.le hv hu.le
  refine ⟨angleList x, v, ⟨angle_period x, hz, ha, hv, hu, hb, ?_⟩, ?_⟩
  · intro η w l
    have h₀ := l.endpoint (a := 0) hn hx hr (by simp) (by simp) hs' hq hd
    have hc₀ := l.bounds (x := 0) hn hr.anti (by simpa only [zero_smul, add_zero] using ha.le)
      (by simpa only [zero_smul, add_zero] using hu.le)
    exact (objective_diff hc₀).hasDerivAt.congr_deriv h₀
  · have hsol := (EvenContact.original_solve hr.contacts hs' hd hq).symm
    have heq := hr.contacts.positions_eq (by omega) (θ := angleList x) rfl hs' hsol
    unfold angleList at heq
    intro i j
    simp only [evaluated, Function.comp_apply, angleList, heq, sub_sub_sub_cancel_right, ← mul_sub,
      norm_mul, Tail.norm_spin, one_mul]

end Erdos1045.Frozen
