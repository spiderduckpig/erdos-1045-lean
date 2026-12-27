module

public import Diameter.MatrixForms
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
import Diameter.BuildAfterSecantSector

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix

/-- The real coordinate of vertex `i` is at `2*i`, the imaginary coordinate at `2*i+1`. -/
def flat (n : ℕ) (p : Coord n) : Fin (2*n) :=
  ⟨2*p.1.val + (if p.2 then 1 else 0), by split <;> omega⟩

theorem flat_injective (n : ℕ) : Function.Injective (flat n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := congrArg Fin.val h
  cases b <;> cases c <;> simp [flat] at he ⊢ <;> omega

def order (n : ℕ) : Coord n ≃ Fin (2*n) :=
  Equiv.ofBijective (flat n) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨flat_injective n, by simp [Coord, Nat.mul_comm]⟩

def affineOrder (n : ℕ) : Option (Coord n) ≃ Fin (2*n+1) :=
  (Equiv.optionCongr (order n)).trans (finSuccEquiv' (Fin.last (2*n))).symm

variable {n : ℕ}

@[simp] theorem order_re (i : Fin n) : (order n (i,false)).val = 2*i.val := rfl

@[simp] theorem order_im (i : Fin n) : (order n (i,true)).val = 2*i.val + 1 := rfl

@[simp] theorem affineOrder_none (n : ℕ) : affineOrder n none = Fin.last (2*n) := by
  simp [affineOrder]

@[simp] theorem affineOrder_some (p : Coord n) :
    affineOrder n (some p) = (order n p).castSucc := by
  change (finSuccEquiv' (Fin.last (2*n))).symm (some (order n p)) = _
  exact finSuccEquiv'_symm_some_below (Fin.castSucc_lt_last _)

variable {ι κ : Type*}

/-- Reindex by the physical row numbers of a stored matrix. -/
def reindex (e : ι ≃ κ) (A : Mat ι) : Mat κ :=
  fun i j => A (e.symm i) (e.symm j)

variable [Fintype ι] [Fintype κ]

theorem quad_reindex (e : ι ≃ κ) (A : Mat ι) (x : ι → ℝ) :
    quad (reindex e A) (x ∘ e.symm) = quad A x := by
  unfold quad
  refine Fintype.sum_equiv e.symm _ _ fun i => ?_
  exact Fintype.sum_equiv e.symm _ _ fun j => rfl

theorem negDef_of_reindex (e : ι ≃ κ) {A : Mat ι} (h : NegDef (reindex e A)) :
    NegDef A := by
  intro x hx
  have hne : x ∘ e.symm ≠ 0 := by
    intro hzero
    apply hx
    funext i
    simpa using congrFun hzero (e i)
  exact (quad_reindex e A x).symm.trans_lt (h _ hne)

/-- A property of a finite grid which is independent of the derivation of its entries. -/
def VerifiedGrid (d : ℕ) (C : ℕ → ℕ → ℤ) : Prop :=
  ∀ {A : Fin d → Fin d → ℝ}, (∀ i j, A i j = A j i) →
    (∀ i j : Fin d, j ≤ i → |1000000000 * A i j + (C i.val j.val : ℝ)| ≤ 1) →
    NegDef A

/-- The remaining entrywise calculation, expressed in the original coordinate type. -/
def OnGrid {d : ℕ} (e : ι ≃ Fin d) (C : ℕ → ℕ → ℤ) (A : Mat ι) : Prop :=
  ∀ i j, e j ≤ e i → |1000000000 * A i j + (C (e i).val (e j).val : ℝ)| ≤ 1

theorem VerifiedGrid.negative {d : ℕ} {C : ℕ → ℕ → ℤ} (h : VerifiedGrid d C)
    {e : ι ≃ Fin d} {A : Mat ι} (hs : ∀ i j, A i j = A j i)
    (hA : OnGrid e C A) : NegDef A := by
  apply negDef_of_reindex e
  refine h (fun i j => hs _ _) ?_
  intro i j hji
  have hle : e (e.symm j) ≤ e (e.symm i) := by simpa
  simpa only [reindex, Equiv.apply_symm_apply] using hA _ _ hle

end Erdos1045.SecantMatrix
