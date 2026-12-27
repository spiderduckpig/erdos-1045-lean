module

public import Diameter.Matrix

@[expose] public section

namespace Erdos1045.SecantMatrix

/-- Integer bounds on an entry of the scaled negative matrix. -/
structure Bounds where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def Bounds.Holds (B : Bounds) (u : ℝ) : Prop := (B.lo : ℝ) ≤ u ∧ u ≤ (B.hi : ℝ)

variable {ι κ : Type*}

/-- This convention makes the symmetric matrix out of its lower triangle. -/
def mirror {α : Type*} [LinearOrder ι] (A : ι → ι → α) (i j : ι) : α :=
  if j ≤ i then A i j else A j i

theorem mirror_symm {α : Type*} [LinearOrder ι] (A : ι → ι → α) (i j : ι) :
    mirror A i j = mirror A j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [mirror, mirror, ite_eq_right h.not_ge, ite_eq_left h.le]
  · rfl
  · rw [mirror, mirror, ite_eq_left h.le, ite_eq_right h.not_ge]

/-- The worst possible row contribution from a closed interval after subtracting
an exact integer Gram entry. The off-diagonal term is minus the larger absolute
endpoint of the residual interval. -/
def margin (diag : Bool) (B : Bounds) (g : ℤ) : ℤ :=
  if diag then B.lo - g else min (B.lo - g) (g - B.hi)

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

def Encloses (b : ℤ) (B : ι → ι → Bounds) (A : ι → ι → ℝ) : Prop :=
  ∀ i j, (B i j).Holds (-((b : ℝ)^2) * A i j)

def rowMargin (Z : ι → κ → ℤ) (B : ι → ι → Bounds) (i : ι) : ℤ :=
  ∑ j, margin (decide (i = j)) (B i j) (gram Z i j)

def Passes (Z : ι → κ → ℤ) (B : ι → ι → Bounds) : Prop := ∀ i, 0 < rowMargin Z B i

instance (Z : ι → κ → ℤ) (B : ι → ι → Bounds) : Decidable (Passes Z B) := by
  unfold Passes
  infer_instance

omit [Fintype ι] in
theorem margin_le_charge {b : ℤ} {B : ι → ι → Bounds} {A : ι → ι → ℝ}
    (hB : Encloses b B A) (Z : ι → κ → ℤ) (i j : ι) :
    (margin (decide (i = j)) (B i j) (gram Z i j) : ℝ) ≤
      charge (residual b Z A) i j := by
  obtain ⟨hl, hu⟩ := hB i j
  by_cases hij : i = j
  · subst j
    simp only [margin, decide_true, ite_true, charge, residual, Int.cast_sub]
    exact sub_le_sub hl le_rfl
  · let g := gram Z i j
    let t := min ((B i j).lo - g) (g - (B i j).hi)
    have ht : (t : ℝ) ≤ (↑((B i j).lo - g) : ℝ) :=
      Int.cast_le.mpr (min_le_left _ _)
    have ht' : (t : ℝ) ≤ (↑(g - (B i j).hi) : ℝ) :=
      Int.cast_le.mpr (min_le_right _ _)
    rw [Int.cast_sub] at ht ht'
    have ha : |-((b : ℝ)^2) * A i j - (g : ℝ)| ≤ -(t : ℝ) :=
      abs_le.mpr ⟨by linarith only [hl, ht], by linarith only [hu, ht']⟩
    simp only [margin, hij, decide_false, Bool.false_eq_true, ite_false, charge, residual]
    simpa only [neg_neg] using neg_le_neg ha

theorem negDef_of_passes {b : ℤ} {Z : ι → κ → ℤ} {B : ι → ι → Bounds}
    {A : ι → ι → ℝ} (hsym : ∀ i j, A i j = A j i) (hB : Encloses b B A)
    (h : Passes Z B) : NegDef A := by
  refine negDef_of_residual b Z A hsym fun i => ?_
  have hpos : 0 < (rowMargin Z B i : ℝ) := Int.cast_pos.mpr (h i)
  unfold rowMargin at hpos
  rw [Int.cast_sum] at hpos
  have hp := hpos.trans_le (Finset.sum_le_sum (fun j _ => margin_le_charge hB Z i j))
  rw [row_charge] at hp
  exact sub_pos.mp hp

/-- It suffices to enclose and store the lower triangle of a symmetric form. -/
theorem negDef_of_lower {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : ℤ} {Z : ι → κ → ℤ} {B : ι → ι → Bounds} {A : ι → ι → ℝ}
    (hsym : ∀ i j, A i j = A j i)
    (hB : ∀ i j, j ≤ i → (B i j).Holds (-((b : ℝ)^2) * A i j))
    (h : Passes Z (mirror B)) : NegDef A := by
  refine negDef_of_passes (b := b) hsym ?_ h
  intro i j
  by_cases hij : j ≤ i
  · rw [mirror, ite_eq_left hij]
    exact hB i j hij
  · rw [mirror, ite_eq_right hij, hsym i j]
    exact hB j i (le_of_not_ge hij)

end Erdos1045.SecantMatrix
