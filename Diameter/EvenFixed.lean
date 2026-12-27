module

public import Diameter.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import Diameter.BuildAfterTailEnvelope

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Metric Set
open scoped NNReal

variable {Q : Type*} [NormedAddCommGroup Q] {R : ℝ} {f : Q → Q}

/-- Select a fixed point in a closed ball whenever one exists. -/
def root (R : ℝ) (f : Q → Q) : Q := by
  classical
  exact if h : ∃ x, ‖x‖ ≤ R ∧ x = f x then h.choose else 0

theorem root_spec (h : ∃ x, ‖x‖ ≤ R ∧ x = f x) :
    ‖root R f‖ ≤ R ∧ root R f = f (root R f) := by
  classical
  unfold root
  rw [dite_eq_left h]
  exact h.choose_spec

/-- A strict self-map of a closed ball with a uniform contraction estimate. -/
structure Cube (R : ℝ) (f : Q → Q) : Prop where
  nonneg : 0 ≤ R
  into : ∀ x, ‖x‖ ≤ R → ‖f x‖ < R
  contract : ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R → ‖f x - f y‖ ≤ 1 / 2 * ‖x - y‖

namespace Cube

theorem uniq (h : Cube R f) {x y : Q} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (ex : x = f x) (ey : y = f y) : x = y := by
  have hc := h.contract x hx y hy
  rw [← ex, ← ey] at hc
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hc]))

variable [CompleteSpace Q]

theorem exists_root (h : Cube R f) : ∃ x, ‖x‖ ≤ R ∧ x = f x := by
  let s := closedBall (0 : Q) R
  have mem (x : Q) : x ∈ s ↔ ‖x‖ ≤ R := by simp [s]
  have hm : MapsTo f s s := fun x hx ↦ (mem _).mpr (h.into x ((mem _).mp hx)).le
  have hc : ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0) (hm.restrict f s s) := by
    refine ⟨by change (1 : ℝ) / 2 < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ (1 : ℝ) / 2 * dist x.val y.val
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    exact h.contract _ ((mem _).mp x.property) _ ((mem _).mp y.property)
  have h0 : (0 : Q) ∈ s := (mem _).mpr (by simpa using h.nonneg)
  obtain ⟨x, hx, hfx, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc h0 (edist_ne_top _ _)
  exact ⟨x, (mem _).mp hx, hfx.symm⟩

theorem eq (h : Cube R f) : root R f = f (root R f) := (root_spec h.exists_root).2

theorem bound (h : Cube R f) : ‖root R f‖ < R := by
  exact h.eq.symm ▸ h.into _ (root_spec h.exists_root).1

theorem unique (h : Cube R f) {x : Q} (hx : ‖x‖ ≤ R) (ex : x = f x) :
    x = root R f := h.uniq hx h.bound.le ex h.eq

end Cube

end Erdos1045.EvenContact
