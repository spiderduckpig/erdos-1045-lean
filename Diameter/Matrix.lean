module

public import Diameter.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterSecant

@[expose] public section

namespace Erdos1045.SecantMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Evaluation of a real quadratic form in coordinates. -/
noncomputable def quad (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

def NegDef (A : ι → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → quad A x < 0

theorem NegDef.eq_zero_of_nonneg {A : ι → ι → ℝ} (h : NegDef A) {x : ι → ℝ}
    (hx : 0 ≤ quad A x) : x = 0 := by
  by_contra hne
  exact (h x hne).not_ge hx

theorem NegDef.contradiction_of_nonneg {A : ι → ι → ℝ} (h : NegDef A)
    {x : ι → ℝ} (hne : x ≠ 0) (hx : 0 ≤ quad A x) : False :=
  (h x hne).not_ge hx

theorem quad_add (A B : ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => A i j + B i j) x = quad A x + quad B x := by
  simp only [quad, add_mul, Finset.sum_add_distrib]

theorem quad_sub (A B : ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => A i j - B i j) x = quad A x - quad B x := by
  simp only [quad, sub_mul, Finset.sum_sub_distrib]

theorem quad_scale (c : ℝ) (A : ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => c * A i j) x = c * quad A x := by
  simp only [quad, Finset.mul_sum, mul_assoc]

omit [Fintype κ] in
theorem quad_sum (s : Finset κ) (A : κ → ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => ∑ k ∈ s, A k i j) x = ∑ k ∈ s, quad (A k) x := by
  simp only [quad, Finset.sum_mul]
  exact Finset.sum_comm_cycle

theorem quad_outer (u v x : ι → ℝ) :
    quad (fun i j => u i * v j) x = (∑ i, u i * x i) * (∑ j, v j * x j) := by
  unfold quad
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Integer Gram product. Rectangular factors are allowed. -/
def gram (Z : ι → κ → ℤ) (i j : ι) : ℤ :=
  ∑ k, Z i k * Z j k

omit [Fintype ι] in
theorem gram_symm (Z : ι → κ → ℤ) (i j : ι) : gram Z i j = gram Z j i :=
  Finset.sum_congr rfl fun k _ => mul_comm (Z i k) (Z j k)

theorem quad_gram (Z : ι → κ → ℤ) (x : ι → ℝ) :
    quad (fun i j => (gram Z i j : ℝ)) x =
      ∑ k, (∑ i, (Z i k : ℝ) * x i) ^ 2 := by
  simp only [gram, Int.cast_sum, Int.cast_mul]
  rw [quad_sum Finset.univ (fun k i j => (Z i k : ℝ) * (Z j k : ℝ))]
  exact Finset.sum_congr rfl fun k _ => by
    rw [quad_outer (fun i => (Z i k : ℝ)) (fun i => (Z i k : ℝ)), sq]

theorem quad_gram_nonneg (Z : ι → κ → ℤ) (x : ι → ℝ) :
    0 ≤ quad (fun i j => (gram Z i j : ℝ)) x := by
  rw [quad_gram]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

variable [DecidableEq ι]

/-- Diagonal coefficients retain their signs. An off-diagonal coefficient is
charged with its worst sign to each of the two incident coordinates. -/
noncomputable def charge (N : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = j then N i i else -|N i j|

theorem row_charge (N : ι → ι → ℝ) (i : ι) :
    (∑ j, charge N i j) = N i i - ∑ j ∈ Finset.univ.erase i, |N i j| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (by simp [charge]) (Finset.sum_congr rfl ?_)
  intro j hj
  exact ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)

omit [Fintype ι] in
theorem charge_pair_le (N : ι → ι → ℝ) (hs : ∀ i j, N i j = N j i) (x : ι → ℝ)
    (i j : ι) :
    charge N i j * (x i)^2 + charge N j i * (x j)^2 ≤ 2 * (N i j * x i * x j) := by
  by_cases hij : i = j
  · subst j
    simp only [charge, ite_true]
    exact le_of_eq (by ring)
  rw [charge, charge, ite_eq_right hij, ite_eq_right (Ne.symm hij), hs j i]
  rcases le_total 0 (N i j) with hp | hn
  · rw [abs_of_nonneg hp]
    nlinarith only [mul_nonneg hp (sq_nonneg (x i + x j))]
  · rw [abs_of_nonpos hn]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (x i - x j))]

/-- Quantitative bound by the diagonal dominance margins. -/
theorem row_margin_le_quad (N : ι → ι → ℝ) (hs : ∀ i j, N i j = N j i) (x : ι → ℝ) :
    (∑ i, (N i i - ∑ j ∈ Finset.univ.erase i, |N i j|) * (x i)^2) ≤ quad N x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => charge_pair_le N hs x i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hswap : (∑ i, ∑ j, charge N j i * (x j)^2) =
      ∑ i, ∑ j, charge N i j * (x i)^2 := Finset.sum_comm
  rw [hswap] at h
  simp only [← row_charge, Finset.sum_mul, quad]
  linarith only [h]

theorem quad_pos_of_dominant (N : ι → ι → ℝ) (hs : ∀ i j, N i j = N j i)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, |N i j| < N i i) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < quad N x := by
  have hne : ∃ i, x i ≠ 0 := by
    by_contra! hzero
    exact hx (funext hzero)
  obtain ⟨i, hi⟩ := hne
  refine lt_of_lt_of_le ?_ (row_margin_le_quad N hs x)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (sub_pos.mpr (h j)).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (sub_pos.mpr (h i)) (sq_pos_of_ne_zero hi)⟩

/-- The residual after approximating the negative of the scaled matrix by a Gram product. -/
noncomputable def residual (b : ℤ) (Z : ι → κ → ℤ) (A : ι → ι → ℝ) (i j : ι) : ℝ :=
  -((b : ℝ)^2) * A i j - (gram Z i j : ℝ)

/-- Strict row dominance of the residual certifies a negative definite form.
No assumption on how the integer factor was obtained is needed. -/
theorem negDef_of_residual (b : ℤ) (Z : ι → κ → ℤ) (A : ι → ι → ℝ)
    (hsym : ∀ i j, A i j = A j i)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, |residual b Z A i j| < residual b Z A i i) :
    NegDef A := by
  intro x hx
  have hs : ∀ i j, residual b Z A i j = residual b Z A j i := by
    intro i j
    unfold residual
    rw [hsym i j, gram_symm Z i j]
  have hp := quad_pos_of_dominant _ hs h x hx
  unfold residual at hp
  rw [quad_sub, quad_scale] at hp
  by_contra! hq
  exact hp.not_ge (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) hq).trans (quad_gram_nonneg Z x)))

end Erdos1045.SecantMatrix
