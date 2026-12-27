module

public import Diameter.Gap
public import Diameter.Selector
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.Positivity

/-!
# Separating finite lists of algebraic numbers

Suppose each position of a vector has a specified list of possible real
roots. Use a rational base large enough to separate two different tuples.
The base is determined by the coefficients of the polynomials, using
a bound on root sizes and a bound on reciprocal root differences.
-/

@[expose] public section
noncomputable section

namespace Erdos1045.Decode

open Finset Polynomial

variable {ι : Type} [Fintype ι]

structure Alphabet (ι : Type) where
  pol : ι → Polynomial ℚ
  nz : ∀ i, pol i ≠ 0

def rootsOf (p : Polynomial ℚ) : Finset ℝ := (p.aroots ℝ).toFinset

theorem mem_rootsOf {p : Polynomial ℚ} {x : ℝ} :
    x ∈ rootsOf p ↔ p ≠ 0 ∧ aeval x p = 0 := by
  rw [rootsOf, Multiset.mem_toFinset, mem_aroots]

theorem card_rootsOf (p : Polynomial ℚ) : (rootsOf p).card ≤ p.natDegree := by
  unfold rootsOf aroots
  refine (Multiset.toFinset_card_le _).trans ?_
  rw [← natDegree_map (algebraMap ℚ ℝ) (p := p)]
  exact Polynomial.card_roots' _

namespace Alphabet

variable (A : Alphabet ι)

def H : ℚ := 1 + ∑ i, Gap.height (A.pol i)
def J : ℚ := 1 + ∑ i, Gap.height (Gap.polynomial (A.pol i) (A.nz i))
def δ : ℚ := (J A)⁻¹
def B : ℚ := 1 + 2 * H A * J A

theorem H_pos : 0 < A.H :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => (Gap.height_pos _).le)
theorem J_pos : 0 < A.J :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => (Gap.height_pos _).le)
theorem δ_pos : 0 < (A.δ : ℝ) := by
  exact_mod_cast inv_pos.mpr A.J_pos
theorem B_pos : 0 < (A.B : ℝ) := by
  have ha : 0 < A.B := add_pos one_pos (mul_pos (mul_pos zero_lt_two A.H_pos) A.J_pos)
  exact_mod_cast ha

theorem balance : (A.B : ℝ) * A.δ = (A.δ : ℝ) + 2 * A.H := by
  have h : A.B * A.δ = A.δ + 2 * A.H := by
    rw [B, δ, add_mul, one_mul, mul_assoc, mul_inv_cancel₀ A.J_pos.ne', mul_one]
  exact_mod_cast h

theorem abs_le (i : ι) {x : ℝ} (hx : x ∈ rootsOf (A.pol i)) : |x| ≤ (A.H : ℝ) := by
  refine (Gap.bound (A.nz i) (mem_rootsOf.mp hx).2).le.trans ?_
  have hs := single_le_sum (f := fun i => Gap.height (A.pol i))
    (fun _ _ => (Gap.height_pos _).le) (mem_univ i)
  exact_mod_cast hs.trans (le_add_of_nonneg_left zero_le_one)

theorem gap (i : ι) {x y : ℝ} (hx : x ∈ rootsOf (A.pol i))
    (hy : y ∈ rootsOf (A.pol i)) (hne : x ≠ y) : (A.δ : ℝ) < |x-y| := by
  refine lt_of_le_of_lt ?_ (Gap.separated (A.nz i)
    (mem_rootsOf.mp hx).2 (mem_rootsOf.mp hy).2 hne)
  have hs := single_le_sum
    (f := fun i => Gap.height (Gap.polynomial (A.pol i) (A.nz i)))
    (fun _ _ => (Gap.height_pos _).le) (mem_univ i)
  unfold δ Gap.separation J
  exact_mod_cast inv_anti₀ (Gap.height_pos _)
    (hs.trans (le_add_of_nonneg_left zero_le_one))

def pack : List ℝ → ℝ
  | [] => 0
  | x::xs => (A.B : ℝ) * pack xs + x

def Valid : List ι → List ℝ → Prop
  | [], [] => True
  | i::is, x::xs => x ∈ rootsOf (A.pol i) ∧ Valid is xs
  | _, _ => False

theorem split {a b x y : ℝ} (h : (A.δ : ℝ) < |a-b|)
    (hx : |x| ≤ (A.H : ℝ)) (hy : |y| ≤ (A.H : ℝ)) :
    (A.δ : ℝ) < |((A.B : ℝ)*a+x) - ((A.B : ℝ)*b+y)| := by
  have h₁ := mul_lt_mul_of_pos_left h A.B_pos
  rw [A.balance, ← abs_of_pos A.B_pos, ← abs_mul] at h₁
  have h₂ := abs_sub x y
  have h₃ := abs_sub ((A.B : ℝ)*a + x - ((A.B : ℝ)*b+y)) (x-y)
  rw [show ((A.B : ℝ)*a + x - ((A.B : ℝ)*b+y)) - (x-y) = A.B * (a-b) by ring] at h₃
  linarith

theorem pack_gap {is : List ι} {xs ys : List ℝ} (hx : A.Valid is xs)
    (hy : A.Valid is ys) (hne : xs ≠ ys) : (A.δ : ℝ) < |A.pack xs - A.pack ys| := by
  induction is generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [Valid]
  | cons i is ih =>
    cases xs with
    | nil => exact False.elim hx
    | cons x xs =>
      cases ys with
      | nil => exact False.elim hy
      | cons y ys =>
        rw [Valid] at hx hy
        rw [pack, pack]
        by_cases e : xs = ys
        · subst ys
          rw [add_sub_add_left_eq_sub]
          exact A.gap i hx.1 hy.1 (fun h => hne (by rw [h]))
        exact A.split (ih hx.2 hy.2 e) (A.abs_le i hx.1) (A.abs_le i hy.1)

end Alphabet
end Erdos1045.Decode
