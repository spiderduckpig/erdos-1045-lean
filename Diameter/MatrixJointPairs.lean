module

public import Diameter.MatrixJointMix
public import Diameter.SecantJointData
import Diameter.BuildAfterProjectionJointFixed

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix.Joint

open Secant (PairArray)
open Secant.Joint (ratio shift)

variable {m : ℕ} [NeZero m]

def logSum (L K : PairArray (2*m)) : Mat (Coord (2*m)) :=
  ∑ i, ∑ j ∈ Finset.Iio i, logBlock Secant.grid L K i j

theorem logSum_symm (L K : PairArray (2*m)) : Sym (logSum L K) :=
  Sym.sum fun _ _ => Sym.sum fun _ _ => Sym.block_sym _ _ _ _ _

def price (l k : ℝ) (z : ℂ) : ℝ := k*z.im^2 - l*z.re^2

theorem quad_logSum (L K : PairArray (2*m)) (y : Fin (2*m) → ℂ) :
    quad (logSum L K) (coords y) =
      ∑ i, ∑ j ∈ Finset.Iio i, price (L i j) (K i j) (ratio y i j) := by
  simp only [logSum, quad_finset_sum, quad_logBlock, price, ratio]

/-- Polarizing the mixed product leaves five ordinary chord forms with
three different types of coefficient. -/
theorem price_pair (l k D a b : ℝ) (X Y E O : ℂ) :
    price 1 1 (Y+X) + price (l-1) (k-1) Y + price (-D) D X +
      price (-(a/4)) (a/4) (2*E) + price (-(b/4)) (b/4) (2*O) =
      Secant.Joint.pair l k D a b X Y E O := by
  simp only [Secant.Joint.pair, Complex.sq_norm, Complex.normSq_apply]
  simp [price, sq, Complex.mul_re, Complex.mul_im]
  ring

def total : Mix := ⟨1,0,1⟩
def direct : Mix := ⟨1,0,0⟩
def shared : Mix := ⟨0,0,1⟩
def even : Mix := ⟨1,-1,0⟩
def odd : Mix := ⟨1,1,0⟩

def pairMatrix (l k D : PairArray (2*m)) (a b : ℝ) : Mat (Index m) :=
  total.pull (logSum (fun _ _ => 1) (fun _ _ => 1)) +
  direct.pull (logSum (fun i j => l i j - 1) (fun i j => k i j - 1)) +
  shared.pull (logSum (fun i j => -D i j) D) +
  even.pull (logSum (fun _ _ => -(a/4)) (fun _ _ => a/4)) +
  odd.pull (logSum (fun _ _ => -(b/4)) (fun _ _ => b/4))

theorem pairMatrix_symm (l k D : PairArray (2*m)) (a b : ℝ) :
    Sym (pairMatrix l k D a b) :=
  ((((total.symm (logSum_symm _ _)).add (direct.symm (logSum_symm _ _))).add
    (shared.symm (logSum_symm _ _))).add (even.symm (logSum_symm _ _))).add
      (odd.symm (logSum_symm _ _))

variable (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ) (i j : Fin (2*m))

theorem ratio_total : ratio (total.points y x) i j = ratio y i j + ratio (shift x) i j := by
  simp [total, Mix.points, ratio, shift]
  ring

theorem ratio_direct : ratio (direct.points y x) i j = ratio y i j := by
  simp [direct, Mix.points, ratio]

theorem ratio_shared : ratio (shared.points y x) i j = ratio (shift x) i j := by
  simp [shared, Mix.points, ratio, shift]

theorem ratio_even : ratio (even.points y x) i j = 2 * ratio (Secant.diameter y) i j := by
  simp [even, Mix.points, ratio, Secant.diameter]
  ring

theorem ratio_odd : ratio (odd.points y x) i j = 2 * ratio (Secant.center y) i j := by
  simp [odd, Mix.points, ratio, Secant.center]
  ring

theorem quad_pairMatrix (l k D : PairArray (2*m)) (a b : ℝ) :
    quad (pairMatrix l k D a b) (vector y x g s) = Secant.Joint.pairs l k D a b x y := by
  simp only [pairMatrix, quad_plus, Mix.quad_pull, quad_logSum, ratio_total, ratio_direct,
    ratio_shared, ratio_even, ratio_odd, ← Finset.sum_add_distrib, Secant.Joint.pairs,
    price_pair]

end Erdos1045.SecantMatrix.Joint
