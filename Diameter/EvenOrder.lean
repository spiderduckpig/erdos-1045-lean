module

public import Diameter.Defs
public import Diameter.RegularMediumGrid
public import Diameter.ConeSelection
public import Diameter.SecantRows
public import Diameter.StationaryOutput

/-!
# Stationary comparisons at a single even order

The scalar, matrix and angle tests put each ordered maximizer in the
comparison region. The selection theorem then restricts its contact word
to the balanced orbit. This gives a global conclusion using only the
certificates at this order.
-/

@[expose] public section

namespace Erdos1045.EvenTrial

open Stationary (Selected Proposal points)
open Secant.Replay (Wins Accepted)

/-- The geometric data needed in addition to the stationary comparison. -/
structure OrderChecks (m : ℕ) [NeZero m] : Prop where
  lower : 21 ≤ m
  upper : m ≤ 63
  selection : Cone.Selection m
  cap : Box.score (Word.canonical m) ≤ (Cone.Plain.scoreCap (2 * m) : ℝ)
  scalar : Spectral.Prices.replay (2 * m) = true
  matrix : Cone.Plain.PSD.check (2 * m) = true
  angles : GridAngle.Ticks.Verified (2 * m)

namespace OrderChecks

variable {m : ℕ} [NeZero m] (d : OrderChecks m) {r : Selected m}

include d

theorem geometry : Word.Localizes m ∧ Word.GridRegion m :=
  Word.local_of_replay (le_trans (by decide : 8 ≤ 21) d.lower) d.upper
    (fun _ => Cone.best_of_single d.selection.one)
    d.cap d.scalar d.matrix d.angles

theorem description (hw : Wins r) :
    Word.Description (m := m) (points r.root) := by
  obtain ⟨h, hr⟩ := d.geometry
  obtain ⟨L, K, hwin⟩ := hw
  exact Word.description_secant (m := m) (le_trans (by decide : 3 ≤ 21) d.lower)
    (h.noLong (le_trans (by decide : 8 ≤ 21) d.lower) d.upper)
    (d.selection.selects d.lower d.upper hr) hr hwin

theorem classified {p : Proposal m} (ha : Accepted p) : Secant.Classified m := by
  obtain ⟨s, _, hw⟩ := ha
  exact ⟨s, d.description hw⟩

theorem sharp (hw : Wins r) {z : Fin (2 * m) → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points r.root) ∧
    (Δ z = Δ (points r.root) ↔
      ∃ e : Equiv.Perm (Fin (2 * m)), Word.Motion (z ∘ e) (points r.root)) := by
  have h := d.description hw
  refine ⟨h.optimal.maximal hz, ?_⟩
  exact ⟨fun he => (h.unique z).mp ⟨hz, he.trans h.optimal.2⟩,
    fun he => ((h.unique z).mpr he).2.trans h.optimal.2.symm⟩

/-- Any solution of the canonical stationary equations in the given ball
recovers the same maximizing polygon. -/
theorem recover (hw : Wins r) {y : Stationary.State (2 * m)}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode r.center) Stationary.radius)
    (hs : Stationary.kkt (Word.endpoints (Word.canonical m)) (regular (2 * m)) y = 0) :
    Word.Description (m := m) (points y) := by
  rw [r.unique y hy hs]
  exact d.description hw

theorem log_bounds (hw : Wins r) :
    (GridTrial.target (2 * m) : ℝ) < Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ)^(2 * m)) ∧
    Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ)^(2 * m)) <
      (GridTrial.target (2 * m) : ℝ) + 1/10^20 := by
  rw [(d.description hw).value]
  exact r.log_bounds

theorem log_digits (hw : Wins r) :
    ⌊Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ)^(2 * m)) * 10^20⌋₊ =
      GridTrial.targetNum (2 * m) := by
  rw [(d.description hw).value]
  exact r.log_digits

end OrderChecks
end Erdos1045.EvenTrial
