module

public import Diameter.WordGlobal
public import Diameter.WordFinite
public import Diameter.SecantComparison
public import Diameter.SecantLift

/-!
# From secant estimates to the exact geometric description

The region estimates refer to ordered optimizers in the positive gauge.
Translation, rotation of the frame, and all equality constraints used
by the matrix tests follow automatically. Only the chord and direction
bounds have to be supplied by localization.
-/

@[expose] public section

namespace Erdos1045.Word

open Secant

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {x : Fin (2 * m) → ℂ}
  {L K B U : PairArray (2 * m)} {τ δ a₀ v : ℝ} {y : Stationary.State (2 * m)}

theorem Realization.gauges (h : Realization s x) : Gauges grid x := by
  rw [grid_eq_regular]
  exact ⟨h.gauge.1, h.gauge.rotation⟩

theorem Realization.localized (h : Realization s x)
    (hc : ChordCaps grid x B U) (hr : Rotations s grid mid x τ δ) (ht : τ < Real.pi / 2) :
    Localized s grid mid x τ δ B U :=
  ⟨h.gauges, h.contacts.endpoints, hc, hr, ht⟩

/-- Bounds uniform over optimal words. -/
structure Region (m : ℕ) [NeZero m] (B U : PairArray (2 * m)) (τ δ : ℝ) : Prop where
  tau : τ < Real.pi / 2
  caps : ∀ s x, Optimal x → Realization (m := m) s x → ChordCaps grid x B U
  rotations : ∀ s x, Optimal x → Realization (m := m) s x → Rotations s grid mid x τ δ

theorem Region.localized (h : Region m B U τ δ) (ho : Optimal x) (hr : Realization s x) :
    Localized s grid mid x τ δ B U :=
  hr.localized (h.caps s x ho hr) (h.rotations s x ho hr) h.tau

/-- Each losing representative may use its own reference, weights and
comparison target. -/
def Loser (s : Fin (2 * m) → Bool)
    (B U : PairArray (2 * m)) (τ δ : ℝ) : Prop :=
  ∃ z₀ L K lam t z, Exclusion s z₀ L K B U lam t τ δ ∧ Feasible (z : Fin (2 * m) → ℂ) ∧
    Real.exp t ≤ Δ z

theorem Loser.excluded {r : ℕ}
    (h : Loser (Filters.word m r) B U τ δ) (hr : Region m B U τ δ) :
    Excluded m r := by
  obtain ⟨_, _, _, _, _, _, he, hf, ht⟩ := h
  exact fun _ hreal ho => he.not_optimal (hr.localized ho hreal) hf ht ho

theorem description_secant (hm : 3 ≤ m) (h : NoLong m) (hs : Selects m)
    (hr : Region m B U τ δ)
    (hw : Winner (canonical m) y L K B U τ δ a₀ v) :
    Description (m := m) (Stationary.points y) :=
  h.description hm hs (fun _ ho hx => hw.eq_of_optimal (hr.localized ho hx) ho)

/-- For orders 16 through 32, the table covers all words. -/
theorem description_secant_small (hl : 8 ≤ m) (hu : m ≤ 16)
    (h : NoLong m) (hr : Region m B U τ δ)
    (hw : Winner (canonical m) y L K B U τ δ a₀ v)
    (he : ∀ r ∈ (Filters.smallReps m).tail,
      Loser (Filters.word m r) B U τ δ) :
    Description (m := m) (Stationary.points y) := by
  apply description_secant (by omega) h _ hr hw
  exact fun _ _ ho hx => hx.balanced_small ho hl hu
    (fun r hmem => (he r hmem).excluded hr)

/-- For orders 34 through 40, the table uses the spectral loss bound. -/
theorem description_secant_medium (hl : 17 ≤ m) (hu : m ≤ 20)
    (h : NoLong m) (hr : Region m B U τ δ)
    (hw : Winner (canonical m) y L K B U τ δ a₀ v)
    (hloss : ∀ s x, Optimal x → Realization (m := m) s x →
      ((2 * m : ℕ) : ℝ) ^ 2 * (Box.score (canonical m) - Box.score s) <
        (Filters.cutoff (2 * m) : ℝ))
    (he : ∀ r ∈ (Filters.mediumReps m).tail,
      Loser (Filters.word m r) B U τ δ) :
    Description (m := m) (Stationary.points y) := by
  apply description_secant (by omega) h _ hr hw
  exact fun s x ho hx => hx.balanced_medium ho hl hu (hloss s x ho hx)
    (fun r hmem => (he r hmem).excluded hr)

end Erdos1045.Word
