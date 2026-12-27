module

public import Diameter.MatrixJointLayout
public import Diameter.SecantJointData
import Diameter.BuildAfterMatrixRoot64

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Secant.Joint (mat ticks)
open Fixed

variable {m : ℕ}

def U (m : ℕ) : Fin m → Fin m → ℤ := Word.Joint.entry (ticks m).U

def SymU (m : ℕ) : Prop := ∀ i j, U m i j = U m j i

instance (m : ℕ) : Decidable (SymU m) := by unfold SymU; infer_instance

noncomputable def upper (m : ℕ) : Mat (Index m)
  | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => mat m i j
  | _, _ => 0

def upperFixed (m : ℕ) : FTable (Index m)
  | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => ⟨U m i j * 10^54, 0⟩
  | _, _ => 0

theorem upper_symm (h : SymU m) : Sym (upper m) := by
  rintro (p | p | b | i) (q | q | c | j) <;> try rfl
  change (U m i j : ℝ) / 10^12 = (U m j i : ℝ) / 10^12
  rw [h i j]

theorem quad_upper (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ) :
    quad (upper m) (vector y x g s) =
      ∑ i, ∑ j, mat m i j * s i * s j := by
  simp [quad, Fintype.sum_sum_type, upper, vector]

theorem valid_upper (m : ℕ) : Valid (upperFixed m) (upper m) := by
  rintro (p | p | b | i) (q | q | c | j) <;> try exact zero _
  change Holds ⟨U m i j * 10^54,0⟩ degreeThree ((U m i j : ℝ)/10^12)
  norm_num [Holds, degreeThree, scale]
  ring

theorem nonpos {ι : Type*} [Fintype ι] {A : Mat ι} (h : NegDef A) (x : ι → ℝ) :
    quad A x ≤ 0 := by
  by_cases hx : x = 0
  · simp [hx, quad]
  · exact (h x hx).le

end Erdos1045.SecantMatrix.Joint
