module

public import Diameter.Selector
public import Diameter.AlgebraValue

/-!
# Isolating the ordered distance product

The polynomial is obtained by a rational determinant depending only on n.
Any pair of rational sequences bracketing the value with arbitrarily small
width supplies a guaranteed stopping criterion for its real-root isolation.
-/

@[expose] public section
noncomputable section

namespace Erdos1045

open Selector

def bracketAnswer (n : ℕ) (lower error : ℕ → ℚ) : ℝ :=
  value (valuePoly n) lower (fun k => lower k + error k)

def bracketIndex (n : ℕ) (lower error : ℕ → ℚ) : ℕ :=
  index (valuePoly n) lower (fun k => lower k + error k)

variable {n : ℕ} {lower error : ℕ → ℚ}

structure ValidBrackets (n : ℕ) (lower error : ℕ → ℚ) : Prop where
  low : ∀ k, (lower k : ℝ) ≤ M n
  high : ∀ k, M n ≤ (lower k : ℝ) + (error k : ℝ)
  fine : ∀ ε : ℝ, 0 < ε → ∃ k, (error k : ℝ) < ε

namespace ValidBrackets

lemma enclosure (h : ValidBrackets n lower error) (k : ℕ) :
    (lower k : ℝ) ≤ M n ∧ M n ≤ ((lower k + error k : ℚ) : ℝ) := by
  rw [Rat.cast_add]
  exact ⟨h.low k, h.high k⟩

lemma narrow (h : ValidBrackets n lower error) (δ : ℝ) (hd : 0 < δ) :
    ∃ k, ((lower k + error k : ℚ) : ℝ) - (lower k : ℝ) < δ := by
  obtain ⟨k, hk⟩ := h.fine δ hd
  exact ⟨k, by rw [Rat.cast_add, add_sub_cancel_left]; exact hk⟩

theorem unique_root (h : ValidBrackets n lower error) :
    let k := bracketIndex n lower error
    candidates (valuePoly n) (lower k) (lower k + error k) = {M n} ∧
    ∀ i < k, ¬ found (valuePoly n) lower (fun j => lower j + error j) i :=
  certificate (a := lower) (b := fun k => lower k + error k)
    (valuePoly_ne_zero n) (valuePoly_aeval n) h.enclosure h.narrow

theorem equation (h : ValidBrackets n lower error) : M n = bracketAnswer n lower error :=
  exact_value (a := lower) (b := fun k => lower k + error k)
    (valuePoly_ne_zero n) (valuePoly_aeval n) h.enclosure h.narrow

end ValidBrackets

end Erdos1045
