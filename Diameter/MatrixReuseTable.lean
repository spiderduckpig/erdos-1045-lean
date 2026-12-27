module

public import Diameter.MatrixReuse

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Reuse

open Enclosure

noncomputable section

/-- Shared table of the sector correction less the gauge penalty.
Each lower entry is indexed by the signs of at most two incident slots. -/
structure Table (m : ℕ) where
  frame : FrameData
  tau : ℚ
  delta : ℚ
  rows : ℕ → ℕ

variable {m : ℕ} [NeZero m]

def Table.sector (X : Table m) (w : Fin (2*m) → Bool) : SectorBoxes m :=
  X.frame.sector (Regular.coefficients w 40 X.tau X.delta 0 0)

def Table.base (X : Table m) (w : Fin (2*m) → Bool) :=
  Direct.base (X.sector w) (Direct.frame X.frame m) w

def Table.extra (X : Table m) (w : Fin (2*m) → Bool) (b : Fin m → Ball) :=
  Direct.extra (X.sector w) (Direct.frame X.frame m) w b

def pos (p : Coord (2*m)) (a b : Bool) : ℕ :=
  4 * (order (2*m) p).val + 2 * a.toNat + b.toNat

/-- Coefficients are stored at scale 10¹¹ with a one-unit radius. -/
def Table.entry (X : Table m) (p q : Coord (2*m)) (a b : Bool) : Ball :=
  ⟨signedDigit 64 (X.rows (pos p a b)) (order (2*m) q).val * 10^55, 10^55⟩

def Allowed (p q : Coord (2*m)) (a b : Bool) : Prop :=
  (a = true → (Sparse.flat m).idx p ∈ (Sparse.flat m).adj q) ∧
  (b = true → (Sparse.flat m).idx p - 1 ∈ (Sparse.flat m).adj q)

instance (p q : Coord (2*m)) (a b : Bool) : Decidable (Allowed p q a b) := by
  unfold Allowed
  infer_instance

def Table.Cell (X : Table m) (p q : Coord (2*m)) : Prop :=
  ∀ a b, Allowed p q a b →
    Within (X.base (prototype ((Sparse.flat m).idx p) a b) p q) (X.entry p q a b)

instance (X : Table m) (p q : Coord (2*m)) : Decidable (X.Cell p q) := by
  unfold Table.Cell
  infer_instance

def Table.Good (X : Table m) : Prop :=
  ∀ p q, order (2*m) q ≤ order (2*m) p → X.Cell p q

def Table.cell (X : Table m) (i j : ℕ) : Bool :=
  match coordinate (2*m) i, coordinate (2*m) j with
  | some p, some q => decide (X.Cell p q)
  | _, _ => false

def Table.scan (X : Table m) (start count : ℕ) : Bool :=
  allRows (fun t => allRows (fun j => X.cell (start+t) j) (start+t+1)) count

variable {X : Table m} {a b c : ℕ}

theorem scan_iff : X.scan a b = true ↔
    ∀ i, a ≤ i → i < a+b → ∀ j, j ≤ i → X.cell i j = true := by
  simp only [Table.scan, Packed.allRows_iff, Nat.lt_succ_iff]
  constructor
  · intro h i hai hib j hji
    have h' := h (i-a) (by omega)
    rw [Nat.add_sub_of_le hai] at h'
    exact h' j hji
  · intro h t ht
    exact h _ (by omega) (by omega)

theorem join (h₁ : X.scan a b = true) (h₂ : X.scan (a+b) c = true) :
    X.scan a (b+c) = true := by
  rw [scan_iff] at h₁ h₂ ⊢
  intro i hi hi'
  rcases lt_or_ge i (a+b) with h | h
  · exact h₁ i hi h
  · exact h₂ i h (by omega)

theorem good_of_check (h : X.scan 0 (2*(2*m)) = true) : X.Good := by
  intro p q hpq
  have hh := scan_iff.mp h _ (Nat.zero_le _) (by
    rw [zero_add]
    exact (order (2*m) p).isLt) _ hpq
  rw [Table.cell, coordinate_order, coordinate_order] at hh
  exact of_decide_eq_true hh

theorem allowed (p q : Coord (2*m)) (w : Fin (2*m) → Bool) :
    Allowed p q (first p q w) (second p q w) := by
  have hv (u : Fin m) : visible u q w = true → u ∈ (Sparse.flat m).adj q := by
    contrapose!
    exact fun hn => by simp [visible, hn]
  exact ⟨hv _, hv _⟩

def Table.lookup (X : Table m) (w : Fin (2*m) → Bool) (b : Fin m → Ball) :
    FTable (Option (Coord (2*m)))
  | some p, some q => X.entry p q (first p q w) (second p q w)
  | p, q => X.extra w b p q

theorem Table.Good.within (h : X.Good) (w : Fin (2*m) → Bool) (b : Fin m → Ball)
    (p q : Option (Coord (2*m))) (hpq : affineOrder (2*m) q ≤ affineOrder (2*m) p) :
    Within (X.extra w b p q) (X.lookup w b p q) := by
  have refl (a : Ball) : Within a a := by simp [Within]
  rcases p with _ | p <;> rcases q with _ | q
  · exact refl _
  · exact refl _
  · exact refl _
  · rw [affineOrder_some, affineOrder_some, Fin.castSucc_le_castSucc_iff] at hpq
    rw [Table.extra, Direct.interior, prototype_eq]
    exact h p q hpq _ _ (allowed p q w)

end

end Erdos1045.SecantMatrix.Fixed.Reuse

