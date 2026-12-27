module

public import Diameter.Defs
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel
import Diameter.BuildAfterGraphMatching

/-!
# Antiperiodic crossing words

For a polygon on `2*m` sites with every opposite pair a diameter,
a true slot `i` prescribes the diameter from `i+1` to `i+m`, and a
false slot prescribes the one from `i` to `i+m+1`.
-/

@[expose] public section

namespace Erdos1045.Word

/-- Length of the two equal outer runs in the balanced half-word. -/
def width (m : ℕ) : ℕ := (m + 1) / 3

/-- Positive, negative, positive runs, with cuts at `a` and `a+b`. -/
def run (a b j : ℕ) : Bool := decide (j < a ∨ a + b ≤ j)

/-- Extend a sign sequence by its negative on the opposite half. -/
def extend (m : ℕ) (f : ℕ → Bool) (i : Fin (2 * m)) : Bool :=
  if i.val < m then f i.val else !(f (i.val - m))

/-- The three-run word with half-length `m` and run lengths `a,b,m-a-b`. -/
def triple (m a b : ℕ) : Fin (2 * m) → Bool := extend m (run a b)

/-- The sign word with balanced runs in palindromic order. -/
def canonical (m : ℕ) : Fin (2 * m) → Bool :=
  triple m (width m) (m - 2 * width m)

/-- Positive run lengths of total `m` and spread at most one. -/
def Lengths (m a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = m ∧
  a ≤ b + 1 ∧ b ≤ a + 1 ∧ a ≤ c + 1 ∧ c ≤ a + 1 ∧ b ≤ c + 1 ∧ c ≤ b + 1

variable {m : ℕ} [NeZero m]

/-- Half a turn on the indices of the polygon. -/
def half (m : ℕ) [NeZero m] : Fin (2 * m) :=
  ⟨m, by have := NeZero.ne m; omega⟩

@[simp] theorem val_half (m : ℕ) [NeZero m] : (half m).val = m := rfl

theorem val_add_half (i : Fin (2 * m)) :
    (i + half m).val = if i.val < m then i.val + m else i.val - m := by
  rw [Fin.val_add_eq_ite, val_half]
  split_ifs <;> omega

@[simp] theorem half_add_half (m : ℕ) [NeZero m] : half m + half m = 0 := by
  apply Fin.ext
  simp [val_add_half]

@[simp] theorem add_half_twice (i : Fin (2 * m)) : i + half m + half m = i := by
  rw [add_assoc, half_add_half, add_zero]

@[simp] theorem neg_half (m : ℕ) [NeZero m] : -half m = half m :=
  neg_eq_iff_add_eq_zero.mpr (half_add_half m)

variable (s : Fin (2 * m) → Bool) (z : Fin (2 * m) → ℂ)

/-- Antiperiodicity makes antipodal slots prescribe the same edge. -/
def Anti : Prop := ∀ i, s (i + half m) = !(s i)

/-- A triple starting at an arbitrary positive run. -/
def Runs (a b : ℕ) : Prop :=
  ∃ t : Fin (2 * m), ∀ i, s (i + t) = triple m a b i

/-- Three balanced runs in a half-period, allowing any cyclic origin. -/
def Balanced : Prop := ∃ a b c, Lengths m a b c ∧ Runs s a b

/-- The prescribed neighbors of a vertex in the diameter graph. -/
def Adj (i j : Fin (2 * m)) : Prop :=
  j = i + half m ∨ (s i = false ∧ j = i + half m + 1) ∨
  (s (i - 1) = true ∧ j = i + half m - 1)

/-- The crossing prescribed in slot `i`. -/
def crossing (i : Fin (2 * m)) : Fin (2 * m) × Fin (2 * m) :=
  if s i then (i + 1, i + half m) else (i, i + half m + 1)

/-- The `m` opposite pairs followed by the `m` crossing pairs. -/
def endpoints (i : Fin (2 * m)) : Fin (2 * m) × Fin (2 * m) :=
  if i.val < m then (i, i + half m) else crossing s (i + half m)

/-- These pairs and only these pairs have distance two. -/
def Contacts : Prop := ∀ i j, ‖z i - z j‖ = 2 ↔ Adj s i j

/-- Geometric constraints on the canonical labeling. -/
def Canonical : Prop :=
  Feasible z ∧ Function.Injective z ∧ Contacts (canonical m) z

theorem anti_extend (m : ℕ) [NeZero m] (f : ℕ → Bool) : Anti (extend m f) := by
  intro i
  by_cases hi : i.val < m
  · simp [extend, val_add_half, hi, show ¬ i.val + m < m by omega]
  · simp [extend, val_add_half, hi, show i.val - m < m by omega]

theorem anti_triple (m a b : ℕ) [NeZero m] : Anti (triple m a b) :=
  anti_extend m (run a b)

theorem anti_canonical (m : ℕ) [NeZero m] : Anti (canonical m) :=
  anti_triple m _ _

end Erdos1045.Word
