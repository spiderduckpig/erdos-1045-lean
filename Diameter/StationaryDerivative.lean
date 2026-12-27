module

public import Diameter.Stationary
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Diameter.BuildAfterGraphCovers

/-! # Derivative tests for roots in a closed coordinate cube -/

@[expose] public section

noncomputable section

open Matrix Metric

namespace Erdos1045.Stationary

variable {ι : Type*} [Fintype ι]

/-- Apply a matrix with real entries to a real vector, continuously. -/
def act (A : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

@[simp] theorem act_apply (A : Matrix ι ι ℝ) (x : ι → ℝ) : act A x = A *ᵥ x := rfl

/-- An enclosure of all Jacobian differences suffices for the two-point remainder. -/
theorem remainder_of_derivative {c : ι → ℝ} {h b : ℝ} {f : (ι → ℝ) → ι → ℝ}
    {J : Matrix ι ι ℝ} {D : (ι → ℝ) → Matrix ι ι ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ closedBall c h, HasFDerivAt f (act (D x)) x)
    (hD : ∀ x ∈ closedBall c h, RowBound (D x - J) b) :
    Remainder f J c h b := by
  have hbound : ∀ x ∈ closedBall c h, ‖act (D x) - act J‖ ≤ b := by
    intro x hx
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro v
    rw [_root_.sub_apply, act_apply, act_apply, ← sub_mulVec]
    exact (hD x hx).apply hb v
  intro x hx y hy
  simpa only [act_apply] using
    (convex_closedBall c h).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f) (f' := fun z => act (D z)) (φ := act J)
      (fun z hz => (hf z hz).hasFDerivWithinAt) hbound hy hx

variable [DecidableEq ι]

/-- Direct interval Newton test. It suffices to enclose the preconditioned Jacobian
on the cube and the preconditioned value at its center. -/
theorem existsUnique_zero_of_derivative {c : ι → ℝ} {h d : ℝ}
    {f : (ι → ℝ) → ι → ℝ} {E : Matrix ι ι ℝ} {D : (ι → ℝ) → Matrix ι ι ℝ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hd' : d < 1)
    (hf : ∀ x ∈ closedBall c h, HasFDerivAt f (act (D x)) x)
    (hD : ∀ x ∈ closedBall c h, RowBound (1 - E * D x) d)
    (hc : ‖E *ᵥ f c‖ ≤ (1 - d) * h) :
    ∃! y, y ∈ closedBall c h ∧ f y = 0 := by
  have hinj := (bijective_of_defect hd hd' (hD c (mem_closedBall_self hh))).1.1
  let g : (ι → ℝ) → ι → ℝ := fun x => x - E *ᵥ f x
  let G := fun x => ContinuousLinearMap.id ℝ (ι → ℝ) - (act E).comp (act (D x))
  have hg : ∀ x ∈ closedBall c h, HasFDerivWithinAt g (G x) (closedBall c h) x := by
    intro x hx
    exact ((hasFDerivAt_id x).sub ((act E).hasFDerivAt.comp x (hf x hx))).hasFDerivWithinAt
  have hbound : ∀ x ∈ closedBall c h, ‖G x‖ ≤ d := by
    intro x hx
    apply ContinuousLinearMap.opNorm_le_bound _ hd
    intro v
    change ‖v - E *ᵥ (D x *ᵥ v)‖ ≤ _
    rw [mulVec_mulVec]
    simpa only [sub_mulVec, one_mulVec] using (hD x hx).apply hd v
  have hLip : ∀ x ∈ closedBall c h, ∀ y ∈ closedBall c h, ‖g x - g y‖ ≤ d * ‖x - y‖ :=
    fun _ hx _ hy => (convex_closedBall c h).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hg hbound hy hx
  have hgc : ‖g c - c‖ ≤ (1 - d) * h := by
    have : g c - c = -(E *ᵥ f c) := by dsimp [g]; abel
    rwa [this, norm_neg]
  obtain ⟨y, ⟨hy, hfy⟩, huniq⟩ := existsUnique_fixedPoint hh hd hd' g hgc hLip
  refine ⟨y, ⟨hy, hinj ?_⟩, ?_⟩
  · change y - E *ᵥ f y = y at hfy
    rw [mulVec_zero]
    exact sub_eq_self.mp hfy
  · rintro x ⟨hx, hfx⟩
    exact huniq x ⟨hx, by simp [g, hfx]⟩

end Erdos1045.Stationary
