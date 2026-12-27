module

public import Diameter.SmallSparse
public import Diameter.MatrixCheck

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open SecantMatrix Finset

/-- A majorant whose coefficients keep exact intervals. -/
structure BForm (d k : ℕ) where
  c : Box
  g : Fin d → Box
  m : Fin d → Fin d → Box
  r : Fin k → Box
  symm : ∀ i j, (m i j).x = (m j i).x

namespace BForm

variable {d k n : ℕ}

def real (f : BForm d k) : Form (Fin d) (Fin k) :=
  ⟨f.c.x,fun i => (f.g i).x,fun i j => (f.m i j).x,fun j => (f.r j).x⟩

instance : Add (BForm d k) := ⟨fun f g =>
  ⟨f.c+g.c,fun i => Box.sparseAdd (f.g i) (g.g i),fun i j => Box.sparseAdd (f.m i j) (g.m i j),
    fun i => Box.sparseAdd (f.r i) (g.r i),
    fun i j => congrArg₂ (·+·) (f.symm i j) (g.symm i j)⟩⟩

instance : Sub (BForm d k) := ⟨fun f g =>
  ⟨f.c-g.c,fun i => Box.sparseSub (f.g i) (g.g i),fun i j => Box.sparseSub (f.m i j) (g.m i j),
    fun i => Box.sparseSub (f.r i) (g.r i),
    fun i j => congrArg₂ (·-·) (f.symm i j) (g.symm i j)⟩⟩

def const (a : Box) : BForm d k := ⟨a,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => rfl⟩
instance : Zero (BForm d k) := ⟨const 0⟩

def lin (v : Fin d → Box) : BForm d k :=
  ⟨0,v,fun _ _ => 0,fun _ => 0,fun _ _ => rfl⟩

def sq (v : Fin d → Box) : BForm d k :=
  ⟨0,fun _ => 0,fun i j => Box.sparseMul (v i) (v j),fun _ => 0,fun i j => mul_comm (v i).x (v j).x⟩

def res (j : Fin k) : BForm d k :=
  ⟨0,fun _ => 0,fun _ _ => 0,fun i => if i = j then 1 else 0,fun _ _ => rfl⟩

def scale (w : Box) (a : BForm d k) : BForm d k :=
  ⟨w*a.c,fun i => Box.sparseMul w (a.g i),fun i j => Box.sparseMul w (a.m i j),
    fun i => Box.sparseMul w (a.r i),
    fun i j => congrArg (fun b => w.x*b) (a.symm i j)⟩

def total (f : Fin n → BForm d k) : BForm d k :=
  ⟨Box.sum fun t => (f t).c,fun i => Box.sparseSum fun t => (f t).g i,
    fun i j => Box.sparseSum fun t => (f t).m i j,fun i => Box.sparseSum fun t => (f t).r i,
    fun i j => by simp only [Box.sparseSum]; exact sum_congr rfl fun t _ => (f t).symm i j⟩

@[simp] theorem real_add (a b : BForm d k) : real (a+b) = a.real + b.real := rfl
@[simp] theorem real_sub (a b : BForm d k) : real (a-b) = a.real - b.real := rfl
@[simp] theorem real_scale (w : Box) (a : BForm d k) :
    real (scale w a) = Form.scale w.x a.real := rfl
@[simp] theorem real_zero : real (0 : BForm d k) = 0 := rfl
@[simp] theorem real_const (a : Box) : real (const a : BForm d k) = Form.const a.x := rfl
@[simp] theorem real_lin (v : Fin d → Box) :
    real (lin v : BForm d k) = Form.lin (fun i => (v i).x) := rfl
@[simp] theorem real_sq (v : Fin d → Box) :
    real (sq v : BForm d k) = Form.sq (fun i => (v i).x) := rfl
@[simp] theorem real_res (j : Fin k) : real (res j : BForm d k) = Form.res j := by
  unfold real res Form.res
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]
@[simp] theorem real_total (f : Fin n → BForm d k) :
    real (total f) = Form.total univ (fun i => (f i).real) := rfl

def aug (f : BForm d k) (t : Box) : Option (Fin d) → Option (Fin d) → Box
  | none,none => f.c-t
  | none,some i | some i,none => f.g i/Box.exactRat 2
  | some i,some j => f.m i j

theorem aug_real (f : BForm d k) (t : Box) (i j : Option (Fin d)) :
    (aug f t i j).x = f.real.aug t.x i j := by
  cases i <;> cases j <;> simp [aug,real,Form.aug]

theorem aug_symm (f : BForm d k) (t : Box) (i j : Option (Fin d)) :
    f.real.aug t.x i j = f.real.aug t.x j i := by
  cases i <;> cases j <;> simp [real,Form.aug,f.symm]

def chargeOK (f : BForm d k) := decide (∀ i, (f.r i).hi 0 = true)

theorem charge_sound {f : BForm d k} (h : f.chargeOK = true) : ∀ i, f.real.r i ≤ 0 := by
  intro i
  have hi := Box.hi_sound ((of_decide_eq_true h) i)
  simpa [real] using hi

end BForm

end Erdos1045.Sine
