module

public import Diameter.Defs
public import Diameter.TailControls
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n]

def angular (θ : Fin n → ℝ) : Pair n → ℂ :=
  ratios (fun i => w i * Complex.exp (((grid θ i : ℝ) : ℂ) * Complex.I) - w i)

def delta (θ q : Fin n → ℝ) (v : ZMod n → ℂ) : Pair n → ℂ :=
  angular θ + (ratios (complete n q) + ratios v)

def poly (δ : Pair n → ℂ) : ℝ :=
  ∑ i, (2 * (δ i).re - ((δ i)^2).re)

def positions (θ q : Fin n → ℝ) (v : ZMod n → ℂ) (i : ZMod n) : ℂ :=
  w i * Complex.exp (((grid θ i : ℝ) : ℂ) * Complex.I) + (complete n q i + v i)

theorem ratios_add (u v : ZMod n → ℂ) : ratios (u+v) = ratios u + ratios v := by
  funext i
  exact chord_add _ _ _ _

theorem ratios_smul (a : ℝ) (v : ZMod n → ℂ) : ratios (a • v) = a • ratios v := by
  funext i
  simp only [ratios, chord, Pi.smul_apply, Complex.real_smul, ← mul_sub, mul_div_assoc]

def ratiosL (n : ℕ) [NeZero n] : (ZMod n → ℂ) →L[ℝ] (Pair n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := ratios
      map_add' := ratios_add
      map_smul' := ratios_smul }

theorem ratiosL_apply (v : ZMod n → ℂ) : ratiosL n v = ratios v := rfl

theorem transverse_add (u v : ZMod n → ℂ) :
    transverse (u+v) = transverse u + transverse v := by
  funext i
  change edgeReal (fun j => u j + v j) _ = _
  rw [edgeReal, chord_add, Complex.add_re, mul_add]
  rfl

theorem transverse_smul (a : ℝ) (v : ZMod n → ℂ) :
    transverse (a • v) = a • transverse v := by
  funext i
  simp only [transverse, edgeReal, chord, Pi.smul_apply, Complex.real_smul, ← mul_sub,
    mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, smul_eq_mul]
  ring

def transverseL (n : ℕ) [NeZero n] : (ZMod n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := transverse
      map_add' := transverse_add
      map_smul' := transverse_smul }

theorem transverseL_apply (v : ZMod n → ℂ) : transverseL n v = transverse v := rfl

theorem one_add_delta (θ q : Fin n → ℝ) (v : ZMod n → ℂ) (i : Pair n) :
    1 + delta θ q v i = ratios (positions θ q v) i := by
  unfold positions
  simp only [delta, angular, Pi.add_apply, ratios, chord_add, chord_sub,
    chord_w (pair_ne_zero i)]
  ring

end Erdos1045.Tail
