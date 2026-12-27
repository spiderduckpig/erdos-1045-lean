module

public import Diameter.AlgebraBarrier
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Finsupp.Option

/-!
# Size of the elimination matrix

Adjoin one slack exponent to identify the monomials of degree at most
N with the monomials of homogeneous degree N in one extra variable.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

namespace Elimination

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private lemma mem_homogeneous (m : Option σ →₀ ℕ) (N : ℕ) :
    m ∈ univ.finsuppAntidiag N ↔ m none + m.some.degree = N := by
  simp [mem_finsuppAntidiag, Fintype.sum_option, Finsupp.degree_eq_sum,
    Finsupp.some_apply]

/-- Exact number of monomials, including the constant. -/
theorem simplex_card (σ : Type*) [Fintype σ] [DecidableEq σ] (N : ℕ) :
    Fintype.card (simplex σ N) = (Fintype.card σ + N).choose (Fintype.card σ) := by
  let H := (univ : Finset (Option σ)).finsuppAntidiag N
  let f : simplex σ N ≃ H :=
    { toFun := fun m => ⟨m.val.optionElim (N - m.val.degree), by
        rw [show H = (univ : Finset (Option σ)).finsuppAntidiag N from rfl, mem_homogeneous, Finsupp.optionElim_apply_none,
          Finsupp.some_optionElim]
        exact Nat.sub_add_cancel (mem_simplex.mp m.property)⟩
      invFun := fun m => ⟨m.val.some, by
        have h := (mem_homogeneous m.val N).mp m.property
        rw [mem_simplex]
        omega⟩
      left_inv := fun m => Subtype.ext (Finsupp.some_optionElim _ _)
      right_inv := fun m => by
        have h := (mem_homogeneous m.val N).mp m.property
        apply Subtype.ext
        change m.val.some.optionElim (N - m.val.some.degree) = m.val
        ext i
        cases i with
        | none => rw [Finsupp.optionElim_apply_none]; omega
        | some a => rw [Finsupp.optionElim_apply_some, Finsupp.some_apply] }
  rw [Fintype.card_congr f, Fintype.card_coe, show H = (univ : Finset (Option σ)).finsuppAntidiag N from rfl,
    card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option,
    show Fintype.card σ + 1 + N - 1 = Fintype.card σ + N by omega,
    Nat.choose_symm_add]

theorem simplex_card_le (σ : Type*) [Fintype σ] (N : ℕ) :
    Fintype.card (simplex σ N) ≤ (N + 1) ^ Fintype.card σ := by
  classical
  let f : simplex σ N → (σ → Fin (N + 1)) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i m.val).trans
      (mem_simplex.mp m.property))⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun he i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

end Elimination

namespace Barrier

open Penalty MvPolynomial
open Elimination (simplex truncation canonMatrix gradient Params)

variable {n : ℕ}

/-- The row and column index set of the readout determinant. -/
def indices (p : Poly n) := simplex (Option (Index n)) (truncation (order n) (rename some p))

def matrix (p : Poly n) : Matrix (indices p) (indices p) Params :=
  canonMatrix (gradient (energy n)) (some none) (order n) (rename some p)

theorem readout_eq (p : Poly n) : readout p = (matrix p).det.trailingCoeff := rfl

theorem card_indices (p : Poly n) : Fintype.card (indices p) =
    ((2*n+2) * order n + (rename some p).totalDegree).choose (2*n+2) := by
  rw [indices, Elimination.simplex_card, truncation, Fintype.card_option, card_index,
    show 2*n+1+1 = 2*n+2 by omega]
  congr 1
  unfold order
  rw [Nat.add_sub_cancel]
  ring

theorem card_indices_linear (p : Poly n) (hp : p.totalDegree ≤ 1) :
    Fintype.card (indices p) ≤ (2*n+2)^(6*n+6) := by
  refine (Elimination.simplex_card_le _ _).trans ?_
  rw [truncation, Fintype.card_option, card_index, show 2*n+1+1 = 2*n+2 by omega,
    show 6*n+6 = 3 * (2*n+2) by omega, pow_mul]
  apply Nat.pow_le_pow_left
  unfold order
  rw [Nat.add_sub_cancel]
  have h := Nat.mul_le_mul_left (2*n+2)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
  nlinarith [(totalDegree_rename_le some p).trans hp]

theorem readout_degree_short (p : Poly n) :
    (readout p).natDegree ≤ (2*n+2)^(4*n+4) := by
  refine (readout_degree p).trans ?_
  rw [show 4*n+4 = 2 * (2*n+2) by omega, pow_mul]
  apply Nat.pow_le_pow_left
  unfold order
  nlinarith [Nat.mul_le_mul_left n (Nat.sub_le n 1)]

theorem readout_degree_uniform (p : Poly n) :
    (readout p).natDegree ≤ (2*n+2)^(6*n+3) := by
  by_cases hn : n = 0
  · subst n
    exact (readout_degree p).trans (by norm_num [order])
  exact (readout_degree_short p).trans (Nat.pow_le_pow_right (by omega) (by omega))

end Barrier

theorem barrierValuePoly_degree_uniform (n : ℕ) :
    (barrierValuePoly n).natDegree ≤ (2*n+2)^(6*n+3) :=
  Barrier.readout_degree_uniform _

end Erdos1045
