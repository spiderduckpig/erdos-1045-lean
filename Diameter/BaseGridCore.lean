module

public import Diameter.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A finite rational lower bound

The contribution of an unordered pair is a squared distance. Thus all comparisons
and products in the grid search use rational arithmetic, with no square roots.
-/

@[expose] public section

namespace Erdos1045

open Finset

variable {n k : ℕ}

theorem Δ_eq_prod_offDiag (z : Fin n → ℂ) :
    Δ z = ∏ p ∈ (univ : Finset (Fin n)).offDiag, ‖z p.1 - z p.2‖ := by
  refine (prod_finset_product' _ univ (fun i => univ.erase i) ?_
    (f := fun i j => ‖z i - z j‖)).symm
  intro p
  simp [ne_comm]

theorem Δ_eq_prod_sq (z : Fin n → ℂ) :
    Δ z = ∏ i, ∏ j, if i < j then ‖z i - z j‖ ^ 2 else 1 := by
  let f (i j : Fin n) := if i < j then ‖z i - z j‖ else 1
  have he : Δ z = ∏ i, ∏ j, f i j * f j i := by
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_erase univ (f := fun j => f i j * f j i) (a := i) (by simp [f])]
    refine prod_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hl | hl
    · simp [f, hl, hl.not_gt, norm_sub_rev (z j) (z i)]
    · simp [f, hl, hl.not_gt]
  simp only [prod_mul_distrib] at he
  have hs : (∏ i, ∏ j, f j i) = ∏ i, ∏ j, f i j := prod_comm
  rw [he, hs, ← sq, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [f, h]

namespace Grid

/-- The coordinates are integers from -2(k+1) through 2(k+1), divided by k+3. -/
abbrev Coord (k : ℕ) := Fin (4 * (k + 1) + 1)

abbrev Point (k : ℕ) := Coord k × Coord k

def coord (i : Coord k) : ℚ :=
  ((i.val : ℚ) - 2 * ((k : ℚ) + 1)) / ((k : ℚ) + 3)

def sqDist (a b : Point k) : ℚ :=
  (coord a.1 - coord b.1) ^ 2 + (coord a.2 - coord b.2) ^ 2

def value (p : Fin n → Point k) : ℚ :=
  ∏ i, ∏ j, if i < j then sqDist (p i) (p j) else 1

def score (p : Fin n → Point k) : ℚ :=
  if ∀ i j, sqDist (p i) (p j) ≤ 4 then value p else 0

noncomputable def site (a : Point k) : ℂ := ⟨(coord a.1 : ℝ), (coord a.2 : ℝ)⟩

theorem sqDist_cast (a b : Point k) :
    (sqDist a b : ℝ) = ‖site a - site b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sqDist, site, sq]

theorem value_cast (p : Fin n → Point k) :
    (value p : ℝ) = Δ (site ∘ p) := by
  rw [Δ_eq_prod_sq]
  simp [value, apply_ite Rat.cast, sqDist_cast]

theorem feasible_iff (p : Fin n → Point k) :
    Feasible (site ∘ p) ↔ ∀ i j, sqDist (p i) (p j) ≤ 4 := by
  have hc (a b : Point k) : sqDist a b ≤ 4 ↔ ‖site a - site b‖ ≤ 2 := by
    have he : sqDist a b ≤ 4 ↔ (sqDist a b : ℝ) ≤ 4 := by norm_cast
    rw [he, sqDist_cast, ← sq_le_sq₀ (norm_nonneg _) zero_le_two]
    norm_num
  simp only [Feasible, Function.comp_apply, hc]

theorem score_eq (p : Fin n → Point k) (hf : Feasible (site ∘ p)) :
    (score p : ℝ) = Δ (site ∘ p) := by
  rw [score, ite_eq_left ((feasible_iff p).mp hf), value_cast]

theorem score_bounds (p : Fin n → Point k) : 0 ≤ (score p : ℝ) ∧ (score p : ℝ) ≤ M n := by
  by_cases h : Feasible (site ∘ p)
  · rw [score_eq p h]
    exact ⟨Δ_nonneg _, Δ_le_M h⟩
  · rw [score, ite_eq_right (mt (feasible_iff p).mpr h), Rat.cast_zero]
    exact ⟨le_rfl, (M_pos n).le⟩

end Grid

/-- The maximum score on a finite, rational grid. -/
def gridLower (n k : ℕ) : ℚ :=
  univ.sup' univ_nonempty (Grid.score (n := n) (k := k))

/-- The same grid evaluated for the square of the ordered product. -/
def gridLowerSq (n k : ℕ) : ℚ := (gridLower n k) ^ 2

theorem gridLower_exists (n k : ℕ) :
    ∃ p : Fin n → Grid.Point k, gridLower n k = Grid.score p := by
  obtain ⟨p, _, hp⟩ := univ.exists_mem_eq_sup' univ_nonempty (Grid.score (n := n) (k := k))
  exact ⟨p, hp⟩

theorem gridLower_nonneg (n k : ℕ) : 0 ≤ (gridLower n k : ℝ) := by
  obtain ⟨p, hp⟩ := gridLower_exists n k
  rw [hp]
  exact (Grid.score_bounds p).1

theorem gridLower_le_M (n k : ℕ) : (gridLower n k : ℝ) ≤ M n := by
  obtain ⟨p, hp⟩ := gridLower_exists n k
  rw [hp]
  exact (Grid.score_bounds p).2

theorem gridLowerSq_le (n k : ℕ) : (gridLowerSq n k : ℝ) ≤ (M n) ^ 2 := by
  rw [gridLowerSq, Rat.cast_pow]
  exact pow_le_pow_left₀ (gridLower_nonneg n k) (gridLower_le_M n k) _

theorem Grid.Δ_le_gridLower (p : Fin n → Grid.Point k) (hp : Feasible (Grid.site ∘ p)) :
    Δ (Grid.site ∘ p) ≤ (gridLower n k : ℝ) := by
  rw [← Grid.score_eq p hp]
  exact_mod_cast (le_sup' Grid.score (mem_univ p) : Grid.score p ≤ gridLower n k)

end Erdos1045
