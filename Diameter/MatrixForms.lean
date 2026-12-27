module

public import Diameter.Matrix
public import Mathlib.Data.Fintype.BigOperators
import Diameter.BuildAfterStationarySparse

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix

variable {ι κ : Type*} [Fintype ι]

abbrev Mat (ι : Type*) := ι → ι → ℝ

/-- Evaluation of a row of coefficients. -/
def lin (u x : ι → ℝ) : ℝ := ∑ i, u i * x i

@[simp] theorem lin_zero (x : ι → ℝ) : lin 0 x = 0 := by simp [lin]

@[simp] theorem lin_add (u v x : ι → ℝ) :
    lin (u + v) x = lin u x + lin v x := by
  simp only [lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem lin_sub (u v x : ι → ℝ) :
    lin (u - v) x = lin u x - lin v x := by
  simp only [lin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem lin_smul (a : ℝ) (u x : ι → ℝ) :
    lin (a • u) x = a * lin u x := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem lin_sum (s : Finset κ) (u : κ → ι → ℝ) (x : ι → ℝ) :
    lin (∑ a ∈ s, u a) x = ∑ a ∈ s, lin (u a) x := by
  simp only [lin, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

@[simp] theorem quad_plus (A B : Mat ι) (x : ι → ℝ) :
    quad (A + B) x = quad A x + quad B x := quad_add A B x

@[simp] theorem quad_minus (A B : Mat ι) (x : ι → ℝ) :
    quad (A - B) x = quad A x - quad B x := quad_sub A B x

@[simp] theorem quad_smul (a : ℝ) (A : Mat ι) (x : ι → ℝ) :
    quad (a • A) x = a * quad A x := quad_scale a A x

@[simp] theorem quad_finset_sum (s : Finset κ) (A : κ → Mat ι) (x : ι → ℝ) :
    quad (∑ a ∈ s, A a) x = ∑ a ∈ s, quad (A a) x := by
  have he : (∑ a ∈ s, A a) = fun i j => ∑ a ∈ s, A a i j := by
    funext i j
    simp only [Finset.sum_apply]
  rw [he, quad_sum]

def outer (u v : ι → ℝ) : Mat ι := fun i j => u i * v j

def square (u : ι → ℝ) : Mat ι := outer u u

@[simp] theorem quad_square (u x : ι → ℝ) : quad (square u) x = (lin u x)^2 := by
  rw [sq]
  exact quad_outer u u x

/-- The symmetric two-by-two block on any two linear measurements. -/
def block (u v : ι → ℝ) (r q t : ℝ) : Mat ι :=
  r • square u + q • (outer u v + outer v u) + t • square v

theorem quad_block (u v x : ι → ℝ) (r q t : ℝ) :
    quad (block u v r q t) x =
      r * (lin u x)^2 + 2 * q * lin u x * lin v x + t * (lin v x)^2 := by
  have huv : quad (outer u v) x = lin u x * lin v x := quad_outer _ _ _
  have hvu : quad (outer v u) x = lin v x * lin u x := quad_outer _ _ _
  simp only [block, quad_plus, quad_smul, quad_square, huv, hvu]
  ring

/-- Symmetrization preserves the polynomial, including for a nonsymmetric input. -/
def symmetrize (A : Mat ι) (i j : ι) : ℝ := (A i j + A j i) / 2

omit [Fintype ι] in
theorem symmetrize_symm (A : Mat ι) (i j : ι) : symmetrize A i j = symmetrize A j i := by
  unfold symmetrize
  rw [add_comm]

@[simp] theorem quad_symmetrize (A : Mat ι) (x : ι → ℝ) :
    quad (symmetrize A) x = quad A x := by
  have ht : quad (fun i j => A j i) x = quad A x := by
    unfold quad
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he : symmetrize A = fun i j => (1/2 : ℝ) * (A i j + A j i) := by
    funext i j
    unfold symmetrize
    ring
  rw [he, quad_scale, quad_add, ht]
  ring

/-- The last coordinate is the constant monomial. -/
def withOne (x : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => x i

omit [Fintype ι] in
theorem withOne_ne_zero (x : ι → ℝ) : withOne x ≠ 0 := by
  intro h
  have he : (1 : ℝ) = 0 := congrFun h none
  exact one_ne_zero he

def affine (c : ℝ) (u : ι → ℝ) : Option ι → ℝ
  | none => c
  | some i => u i

@[simp] theorem lin_affine (c : ℝ) (u x : ι → ℝ) :
    lin (affine c u) (withOne x) = c + lin u x := by
  simp only [lin, Fintype.sum_option, affine, withOne, mul_one]

/-- A constant and a linear term are placed in the border of a homogeneous matrix. -/
def border (c : ℝ) (u : ι → ℝ) (A : Mat ι) : Mat (Option ι)
  | none, none => c
  | some i, none => u i / 2
  | none, some j => u j / 2
  | some i, some j => A i j

@[simp] theorem quad_border (c : ℝ) (u x : ι → ℝ) (A : Mat ι) :
    quad (border c u A) (withOne x) = c + lin u x + quad A x := by
  have hu : (∑ i, u i / 2 * x i) = lin u x / 2 := by
    simp only [lin, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [quad, Fintype.sum_option, border, withOne, mul_one, Finset.sum_add_distrib, hu]
  ring

/-- Real and imaginary coordinates of each vertex, in that order. -/
abbrev Coord (n : ℕ) := Fin n × Bool

variable {n : ℕ}

def coords (x : Fin n → ℂ) (p : Coord n) : ℝ :=
  if p.2 then (x p.1).im else (x p.1).re

def lift (x : Fin n → ℂ) := withOne (coords x)

theorem coords_ne_zero {x : Fin n → ℂ} (hx : x ≠ 0) : coords x ≠ 0 := by
  intro h
  apply hx
  funext i
  exact Complex.ext (congrFun h (i, false)) (congrFun h (i, true))

theorem lift_ne_zero (x : Fin n → ℂ) : lift x ≠ 0 := withOne_ne_zero _

def axis (i : Fin n) (b : Bool) (p : Coord n) : ℝ :=
  if p = (i,b) then 1 else 0

@[simp] theorem lin_axis (i : Fin n) (b : Bool) (x : Fin n → ℂ) :
    lin (axis i b) (coords x) = coords x (i,b) := by
  simp [lin, axis]

@[simp] theorem coords_real (i : Fin n) (x : Fin n → ℂ) : coords x (i, false) = (x i).re := rfl

@[simp] theorem coords_imag (i : Fin n) (x : Fin n → ℂ) : coords x (i, true) = (x i).im := rfl

/-- Coefficient row of a component of a vertex difference. -/
def diff (i j : Fin n) (b : Bool) := axis i b - axis j b

@[simp] theorem lin_diff_re (i j : Fin n) (x : Fin n → ℂ) :
    lin (diff i j false) (coords x) = (x i - x j).re := by
  simp only [diff, lin_sub, lin_axis, coords_real, Complex.sub_re]

@[simp] theorem lin_diff_im (i j : Fin n) (x : Fin n → ℂ) :
    lin (diff i j true) (coords x) = (x i - x j).im := by
  simp only [diff, lin_sub, lin_axis, coords_imag, Complex.sub_im]

def pair (i j : Fin n) (r q t : ℝ) : Mat (Coord n) :=
  block (diff i j false) (diff i j true) r q t

theorem quad_pair (i j : Fin n) (r q t : ℝ) (x : Fin n → ℂ) :
    quad (pair i j r q t) (coords x) =
      r * (x i - x j).re^2 + 2 * q * (x i - x j).re * (x i - x j).im +
      t * (x i - x j).im^2 := by
  rw [pair, quad_block, lin_diff_re, lin_diff_im]

end Erdos1045.SecantMatrix
