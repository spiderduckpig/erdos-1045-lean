module

public import Diameter.WordOrdered
public import Mathlib.Tactic.IntervalCases

/-!
# Combining the nine descriptions at orders 16 through 32

Each order contributes only its described polygon. The cyclic indexing
and sign classification are recovered uniformly.
-/

@[expose] public section

namespace Erdos1045.Word

structure Descriptions16_32 : Prop where
  n16 : ∃ z : Fin 16 → ℂ, Description (m := 8) z
  n18 : ∃ z : Fin 18 → ℂ, Description (m := 9) z
  n20 : ∃ z : Fin 20 → ℂ, Description (m := 10) z
  n22 : ∃ z : Fin 22 → ℂ, Description (m := 11) z
  n24 : ∃ z : Fin 24 → ℂ, Description (m := 12) z
  n26 : ∃ z : Fin 26 → ℂ, Description (m := 13) z
  n28 : ∃ z : Fin 28 → ℂ, Description (m := 14) z
  n30 : ∃ z : Fin 30 → ℂ, Description (m := 15) z
  n32 : ∃ z : Fin 32 → ℂ, Description (m := 16) z

namespace Descriptions16_32

variable {m : ℕ} [NeZero m]

theorem description (h : Descriptions16_32) (hl : 8 ≤ m) (hu : m ≤ 16) :
    ∃ z : Fin (2 * m) → ℂ, Description z := by
  interval_cases m
  · exact h.n16
  · exact h.n18
  · exact h.n20
  · exact h.n22
  · exact h.n24
  · exact h.n26
  · exact h.n28
  · exact h.n30
  · exact h.n32

theorem unique (h : Descriptions16_32) (hl : 8 ≤ m) (hu : m ≤ 16) :
    ∃! z : Fin (2 * m) → ℂ, Description z := by
  obtain ⟨_, d⟩ := h.description hl hu
  exact d.unique_description (by omega)

theorem selects (h : Descriptions16_32) (hl : 8 ≤ m) (hu : m ≤ 16) : Selects m := by
  obtain ⟨_, d⟩ := h.description hl hu
  exact d.selects (by omega)

theorem noLong (h : Descriptions16_32) (hl : 8 ≤ m) (hu : m ≤ 16) : NoLong m := by
  obtain ⟨_, d⟩ := h.description hl hu
  exact d.noLong (by omega)

theorem balanced_iff (h : Descriptions16_32) (hl : 8 ≤ m) (hu : m ≤ 16)
    (s : Fin (2 * m) → Bool) : Balanced s ↔ ∃! x, Optimal x ∧ Realization s x := by
  obtain ⟨_, d⟩ := h.description hl hu
  exact d.balanced_iff (by omega)

end Descriptions16_32

end Erdos1045.Word
