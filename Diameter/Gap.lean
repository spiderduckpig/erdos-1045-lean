module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Rat.Floor

/-!
# An explicit separation bound for distinct real roots

If A is the rational algebra obtained by adjoining a formal root of p,
multiplication by X ⊗ 1 − 1 ⊗ X in A ⊗ A is a rational linear map.
Its characteristic polynomial annihilates every difference of two
real roots. The reversed characteristic polynomial bounds the
reciprocals of all nonzero differences, even if p has multiple roots.
-/

@[expose] public section
noncomputable section

namespace Erdos1045.Gap

open Polynomial
open scoped TensorProduct

def diff (p : Polynomial ℚ) : AdjoinRoot p ⊗[ℚ] AdjoinRoot p :=
  (AdjoinRoot.root p ⊗ₜ[ℚ] (1 : AdjoinRoot p)) -
  ((1 : AdjoinRoot p) ⊗ₜ[ℚ] AdjoinRoot.root p)

def eliminant (p : Polynomial ℚ) (hp : p.Monic) : Polynomial ℚ :=
  letI := hp.finite_adjoinRoot
  (Algebra.lmul ℚ _ (diff p)).charpoly

theorem monic {p : Polynomial ℚ} (h : p.Monic) : (eliminant p h).Monic := by
  let := h.finite_adjoinRoot
  exact LinearMap.charpoly_monic (Algebra.lmul ℚ _ (diff p))

theorem aeval_diff {p : Polynomial ℚ} (h : p.Monic)
    {x y : ℝ} (hx : aeval x p = 0) (hy : aeval y p = 0) :
    aeval (x-y) (eliminant p h) = 0 := by
  let := h.finite_adjoinRoot
  let f := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ ℝ) x hx
  let g := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ ℝ) y hy
  let φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hφ : φ (diff p) = x - y := by
    simp [φ, diff, f, g, Algebra.TensorProduct.lift_tmul]
    exact congrArg₂ (· - ·) (AdjoinRoot.liftAlgHom_root p (Algebra.ofId ℚ ℝ) x hx)
      (AdjoinRoot.liftAlgHom_root p (Algebra.ofId ℚ ℝ) y hy)
  have hh : aeval (diff p) (eliminant p h) = 0 :=
    Algebra.aeval_self_charpoly_lmul (R := ℚ) (diff p)
  rw [← hφ, aeval_algHom_apply, hh, map_zero]

def polynomial (p : Polynomial ℚ) (hp : p ≠ 0) : Polynomial ℚ :=
  (eliminant _ (monic_mul_leadingCoeff_inv hp)).reverse

theorem nonzero {p : Polynomial ℚ} (hp : p ≠ 0) : polynomial p hp ≠ 0 :=
  fun h => (monic (monic_mul_leadingCoeff_inv hp)).ne_zero (reverse_eq_zero.mp h)

theorem aeval_inv_sub {p : Polynomial ℚ} (hp : p ≠ 0)
    {x y : ℝ} (hx : aeval x p = 0) (hy : aeval y p = 0) (hne : x ≠ y) :
    aeval (x-y)⁻¹ (polynomial p hp) = 0 := by
  let := invertibleOfNonzero (sub_ne_zero.mpr hne)
  rw [polynomial, aeval_def, ← invOf_eq_inv]
  apply (eval₂_reverse_eq_zero_iff _ _ _).mpr
  exact aeval_diff (monic_mul_leadingCoeff_inv hp)
    (by rw [map_mul, hx, zero_mul]) (by rw [map_mul, hy, zero_mul])

/-- An upper bound using only rational coefficients. -/
def height (p : Polynomial ℚ) : ℚ :=
  (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) / |p.leadingCoeff| + 1

theorem height_pos (p : Polynomial ℚ) : 0 < height p := by
  unfold height
  positivity

theorem bound {p : Polynomial ℚ} (hp : p ≠ 0)
    {x : ℝ} (hx : aeval x p = 0) : |x| < (height p : ℝ) := by
  have h : (p.map (algebraMap ℚ ℝ)).IsRoot x := by
    rwa [IsRoot.def, eval_map, ← aeval_def]
  have hb := h.norm_lt_cauchyBound (map_ne_zero hp)
  have hle : (p.map (algebraMap ℚ ℝ)).cauchyBound ≤
      (∑ i ∈ Finset.range p.natDegree, ‖(algebraMap ℚ ℝ) (p.coeff i)‖₊) /
      ‖(algebraMap ℚ ℝ) p.leadingCoeff‖₊ + 1 := by
    rw [cauchyBound, leadingCoeff_map, natDegree_map]
    gcongr
    refine Finset.sup_le fun i hi => ?_
    rw [coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖(algebraMap ℚ ℝ) (p.coeff i)‖₊)
      (fun _ _ => bot_le) hi
  have hr := NNReal.coe_lt_coe.mpr (hb.trans_le hle)
  simpa [height, Real.norm_eq_abs] using hr

/-- Distinct real roots are separated by more than this rational. -/
def separation (p : Polynomial ℚ) (hp : p ≠ 0) : ℚ := (height (polynomial p hp))⁻¹

theorem separation_pos (p : Polynomial ℚ) (hp : p ≠ 0) : 0 < separation p hp :=
  inv_pos.mpr (height_pos _)

theorem separated {p : Polynomial ℚ} (hp : p ≠ 0)
    {x y : ℝ} (hx : aeval x p = 0) (hy : aeval y p = 0) (hne : x ≠ y) :
    (separation p hp : ℝ) < |x-y| := by
  have hh := bound (nonzero hp) (aeval_inv_sub hp hx hy hne)
  rw [abs_inv] at hh
  rw [separation, Rat.cast_inv]
  exact (inv_lt_comm₀ (by exact_mod_cast height_pos (polynomial p hp))
    (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hh

end Erdos1045.Gap
