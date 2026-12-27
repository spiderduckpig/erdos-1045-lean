module

public import Diameter.WordSecant
public import Diameter.FiltersBest
import Diameter.BuildAfterRegularComparison20

/-!
# The candidate lists and exact score gap at all finite orders

For every half-length from 8 through 63 the first code belongs to
the balanced orbit. Only the remaining entries need strict comparisons.
-/

@[expose] public section

namespace Erdos1045.Word

open Filters Secant

theorem first_all {m : ℕ} (hl : 8 ≤ m) (hu : m ≤ 63) :
    (reps m).head? = some (firstCode m) := by
  have ht : ∀ i : Fin 64, 8 ≤ i.val → (reps i.val).head? = some (firstCode i.val) := by
    decide +kernel
  exact ht ⟨m, by omega⟩ hl

theorem tail_count :
    ((List.range 56).map fun k => (reps (8 + k)).tail.length).sum = 2650 := by
  decide +kernel

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

/-- Sharp classification of the discrete maximizers, including a gap
for words outside the balanced orbit. -/
theorem balanced_iff_gap (hl : 8 ≤ m) (hu : m ≤ 63) (hs : Anti s) :
    Balanced s ↔ ((2 * m : ℕ) : ℝ) ^ 2 * (Box.score (Word.canonical m) - Box.score s) < 8 := by
  constructor
  · intro h
    rw [Box.score_of_balanced h, sub_self, mul_zero]
    norm_num
  · intro h
    obtain ⟨_, x, hx, he, ho⟩ := (Filters.gap hl hu hs).resolve_right h.not_ge
    rw [← he]
    apply (balanced_orbit_iff hx ho).mp
    rw [Filters.word_balancedCode]
    exact balanced_canonical (by omega)

theorem score_eq_iff_balanced (hl : 8 ≤ m) (hu : m ≤ 63) (hs : Anti s) :
    Box.score s = Box.score (Word.canonical m) ↔ Balanced s := by
  refine ⟨fun h => (balanced_iff_gap hl hu hs).mpr ?_, Box.score_of_balanced⟩
  rw [h, sub_self, mul_zero]
  norm_num

theorem Realization.balanced_finite (h : Realization s z) (ho : Optimal z)
    (hl : 8 ≤ m) (hu : m ≤ 63)
    (hloss : 17 ≤ m → ((2 * m : ℕ) : ℝ) ^ 2 *
      (Box.score (Word.canonical m) - Box.score s) < (cutoff (2 * m) : ℝ))
    (hex : ∀ r ∈ (reps m).tail, Excluded m r) : Balanced s := by
  apply h.balanced_of_tail (by omega) ho (first_all hl hu) _ hex
  intro x hx he
  apply filter_cover hl hu x hx
  intro hm
  rw [loss, he]
  exact hloss hm

variable {L K B U : PairArray (2 * m)} {τ δ a₀ v : ℝ} {y : Stationary.State (2 * m)}

theorem description_secant_finite (hl : 8 ≤ m) (hu : m ≤ 63)
    (h : NoLong m) (hr : Region m B U τ δ)
    (hw : Winner (canonical m) y L K B U τ δ a₀ v)
    (hloss : 17 ≤ m → ∀ s x, Optimal x → Realization (m := m) s x →
      ((2 * m : ℕ) : ℝ) ^ 2 * (Box.score (Word.canonical m) - Box.score s) <
        (cutoff (2 * m) : ℝ))
    (he : ∀ r ∈ (reps m).tail, Loser (word m r) B U τ δ) :
    Description (m := m) (Stationary.points y) := by
  apply description_secant (by omega) h _ hr hw
  exact fun s x ho hx => hx.balanced_finite ho hl hu (fun hm => hloss hm s x ho hx)
    (fun r hmem => (he r hmem).excluded hr)

end Erdos1045.Word
