module

public import Diameter.ProjectionCholeskyUpdate

/-!
# Direct kernel test for a symmetric matrix in a fixed grid

Column k is evaluated from the entries C i k with k ≤ i. Each subsequent
row keeps only the coordinates above the completed part of the factor.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Cholesky.Slim

open Quick

def key (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | i+1 => f (i+1)

def step (n k : ℕ) (C : Table) (R : ℕ → ℕ) : ℕ → ℕ :=
  let v := key (coeff C k R)
  let P := pack (fun t => v (k+1+t)) (n-(k+1))
  let M := U * ones (n-(k+1))
  key (fun i => advance P M (v i) (R i))

def check (n k : ℕ) (C : Table) (R : ℕ → ℕ) :=
  let p := d C k R
  decide (0 < p) && decide (p ≤ U) &&
  decide (R k % B + p*p + 60000000000000000000 ≤ A C k k) &&
  allRows (fun t =>
    let v := key (coeff C k R) (k+1+t)
    decide (0 < v) && decide (v ≤ 200000000000000000)) (n-(k+1))

def run (n : ℕ) (C : Table) : ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, _ => true
  | len+1, k, R => check n k C R && run n C len (k+1) (step n k C R)

def test (n : ℕ) (C : Table) := run n C n 0 (fun _ => H * ones n)

variable {n k : ℕ} {C : Table}

theorem key_eq (f : ℕ → ℕ) : key f = f := by
  funext i
  cases i <;> rfl

theorem step_eq (n k : ℕ) (C : Table) :
    step n k C (Quick.rows n C k) = Quick.rows n C (k+1) := by
  simp only [step, key_eq, Quick.rows]

theorem check_eq (n k : ℕ) (C : Table) :
    check n k C (Quick.rows n C k) = Quick.good n C k := by
  simp only [check, key_eq, Quick.good]

theorem run_good (n : ℕ) (C : Table) (len k : ℕ)
    (h : run n C len k (Quick.rows n C k) = true) :
    ∀ j, k ≤ j → j < k + len → Quick.good n C j = true := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    rw [run, check_eq, step_eq, Bool.and_eq_true] at h
    intro j hj hj'
    rcases hj.eq_or_lt with e | e
    · exact e ▸ h.1
    · exact ih (k+1) h.2 j e (by omega)

theorem verified (hn : n ≤ 256) (h : test n C = true) : VerifiedGrid n C := by
  apply Cholesky.verified hn
  apply Quick.regular hn
  apply Packed.allRows_iff.mpr
  intro j hj
  exact run_good n C n 0 h j (by omega) (by omega)

end Erdos1045.SecantMatrix.Cholesky.Slim
