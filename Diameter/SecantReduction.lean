module

public import Diameter.Defs
public import Diameter.SecantRows
public import Diameter.WordNarrowGrid
import Diameter.BuildAfterWordLowGeometry

/-!
# Global conclusions from the finite stationary tests
-/

@[expose] public section

namespace Erdos1045.Secant.Replay

open Stationary (Proposal Selected)

variable {m : ℕ} [NeZero m]

theorem Wins.description {r : Selected m} (h : Wins r) (hl : 17 ≤ m) (hu : m ≤ 63) :
    Word.Description (m := m) (Stationary.points r.root) := by
  obtain ⟨l,k,hw⟩ := h
  exact Word.description_finite hl hu hw

theorem Accepted.classified {p : Proposal m} (h : Accepted p)
    (hl : 17 ≤ m) (hu : m ≤ 63) : Classified m := by
  obtain ⟨r,_,hw⟩ := h
  exact ⟨r,hw.description hl hu⟩

theorem remainder_of_acceptance
    (h : ∀ (k : ℕ) [NeZero k] (hl : 24 ≤ k) (hu : k ≤ 63),
      Accepted (Proposal.choose k hl hu)) :
    Beyond 23 := by
  intro k _ hl ht hu
  exact (h k ht hu).classified hl hu

theorem remainder_of_check {data : ∀ k : ℕ, Data k} (h : check data = true) :
    Beyond 23 :=
  remainder_of_acceptance (all_accepted_of_check h)

theorem through_of_check {data : ∀ k : ℕ, Data k} (ha : Through 23)
    (hb : check data = true) : Through 63 :=
  ha.join (remainder_of_check hb)

/-- The selected root from any stationary certificate is the global
optimizer as soon as the comparison has been checked at its center. -/
theorem description_of_compares {Y : Stationary.Grid.Input (2*m)}
    (hl : 17 ≤ m) (hu : m ≤ 63)
    (h : Compares Y) (r : Selected m) (he : r.center = Y) :
    Word.Description (m := m) (Stationary.points r.root) :=
  (h r he).description hl hu

theorem remainder_of_components (hr : Roots) (hc : Comparisons) : Beyond 23 :=
  remainder_of_acceptance (all_accepted_iff.mpr ⟨hr,hc⟩)

theorem through_of_components (ha : Through 23) (hr : Roots) (hc : Comparisons) :
    Through 63 :=
  ha.join (remainder_of_components hr hc)

end Erdos1045.Secant.Replay
