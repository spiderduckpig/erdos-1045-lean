module

public import Diameter.MatrixSector
public import Diameter.SecantJointDefs
import Diameter.BuildGroup0040

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix.Joint

/-- Coordinates in the order displacement, center field, complex coefficient, signs. -/
abbrev Index (m : ℕ) := Coord (2*m) ⊕ Coord m ⊕ Bool ⊕ Fin m

variable {m : ℕ}

def vector (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ) : Index m → ℝ
  | .inl i => coords y i
  | .inr (.inl i) => coords x i
  | .inr (.inr (.inl b)) => if b then g.im else g.re
  | .inr (.inr (.inr i)) => s i

def yRow (u : Coord (2*m) → ℝ) : Index m → ℝ := Sum.elim u 0

def xRow (u : Coord m → ℝ) : Index m → ℝ := Sum.elim 0 (Sum.elim u 0)

def gRow (u : Bool → ℝ) : Index m → ℝ := Sum.elim 0 (Sum.elim 0 (Sum.elim u 0))

def sRow (i : Fin m) : Index m → ℝ :=
  Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (fun j => if j = i then 1 else 0)))

variable (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ)

@[simp] theorem lin_yRow (u : Coord (2*m) → ℝ) :
    lin (yRow u) (vector y x g s) = lin u (coords y) := by
  simp [lin, Fintype.sum_sum_type, yRow, vector]

@[simp] theorem lin_xRow (u : Coord m → ℝ) :
    lin (xRow u) (vector y x g s) = lin u (coords x) := by
  simp [lin, Fintype.sum_sum_type, xRow, vector]

@[simp] theorem lin_gRow (u : Bool → ℝ) :
    lin (gRow u) (vector y x g s) = u false * g.re + u true * g.im := by
  simp [lin, Fintype.sum_sum_type, gRow, vector, add_comm]

@[simp] theorem lin_sRow (i : Fin m) : lin (sRow i) (vector y x g s) = s i := by
  simp [lin, Fintype.sum_sum_type, sRow, vector]

variable [NeZero m]

def fRow (i : Fin m) : Index m → ℝ := Secant.Joint.amp m • sRow i

def pRow (i : Fin m) : Index m → ℝ :=
  gRow fun b => if b then 2 * (Secant.mid i).re else 2 * (Secant.mid i).im

omit [NeZero m] in
@[simp] theorem lin_fRow (i : Fin m) :
    lin (fRow i) (vector y x g s) = Secant.Joint.amp m * s i := by
  rw [fRow, lin_smul, lin_sRow]

@[simp] theorem lin_pRow (i : Fin m) :
    lin (pRow i) (vector y x g s) = Secant.Joint.freq g i := by
  simp [pRow, Secant.Joint.freq, Complex.mul_im]
  ring

end Erdos1045.SecantMatrix.Joint
