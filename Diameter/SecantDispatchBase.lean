module

public import Diameter.Defs
public import Diameter.StationarySelected
public import Diameter.WordTarget
import Diameter.BuildAfterWordIdentify

/-!
# Combining stationary classifications on consecutive even orders

A solved order supplies both the selected stationary root (including
its interval and value certificates) and the global classification.
Indices of this range are half-orders.
-/

@[expose] public section

namespace Erdos1045.Secant

open Stationary (Selected points)

def Classified (m : ℕ) [NeZero m] : Prop :=
  ∃ r : Selected m, Word.Description (m := m) (points r.root)

def Through (k : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m], 17 ≤ m → m ≤ k → Classified m

def Beyond (k : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m], 17 ≤ m → k < m → m ≤ 63 → Classified m

namespace Through

variable {k m : ℕ}

theorem start : Through 16 := by
  intro m _ hl hu
  omega

theorem next_order (h : Through k) (ha : Classified (k+1)) : Through (k+1) := by
  intro m _ hl hu
  rcases Nat.eq_or_lt_of_le hu with he | he
  · subst m
    exact ha
  · exact h m hl (by omega)

theorem join (h : Through k) (hr : Beyond k) : Through 63 := by
  intro m _ hl hu
  rcases le_or_gt m k with hk | hk
  · exact h m hl hk
  · exact hr m hl hk hu

variable [NeZero m]

theorem selected (h : Through k) (hl : 17 ≤ m) (hu : m ≤ k) :
    ∃ r : Selected m, Word.Description (m := m) (points r.root) :=
  h m hl hu

theorem description (h : Through k) (hl : 17 ≤ m) (hu : m ≤ k) :
    ∃ z : Fin (2*m) → ℂ, Word.Description (m := m) z := by
  obtain ⟨r,hr⟩ := h m hl hu
  exact ⟨points r.root,hr⟩

theorem log_bounds (h : Through k) (hl : 17 ≤ m) (hu : m ≤ k) :
    (GridTrial.target (2*m) : ℝ) < Real.log (M (2*m) / ((2*m:ℕ):ℝ)^(2*m)) ∧
    Real.log (M (2*m) / ((2*m:ℕ):ℝ)^(2*m)) < (GridTrial.target (2*m) : ℝ) + 1/10^20 := by
  obtain ⟨r,hr⟩ := h m hl hu
  rw [hr.value]
  exact r.log_bounds

end Through

end Erdos1045.Secant
