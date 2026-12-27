module

public import Diameter.SaturationPackAtoms

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

variable {d k n : ℕ}

namespace Radix.Code

open SecantMatrix.Fixed

def valid (p : Radix.Code) := p.ok && decide (p.cap < bias)

theorem read_sound {p : Radix.Code} {v : Cell d k → ℝ} (h : p.Represents v)
    (hp : p.valid = true) (i : Cell d k) :
    Holds ⟨read p.data.c i,read p.data.r i⟩ ((scale:ℝ)^p.deg) (v i) := by
  obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hp
  have hm : p.cap < bias := of_decide_eq_true hb
  obtain ⟨a,he,hv⟩ := h ha
  have hc (j : Cell d k) : |(a j).c| < bias := by
    have h₁ := (hv j).1.2
    have h₂ := (hv j).1.radius
    have h₃ := (hv j).2
    unfold Triple.size at h₃
    omega
  have hr (j : Cell d k) : |(a j).r| < bias := by
    have h₁ := (hv j).1.magnitude
    have h₂ := (hv j).1.radius
    have h₃ := (hv j).2
    unfold Triple.size at h₃
    rw [abs_of_nonneg h₂]
    omega
  rw [← he]
  simp only [pack,read_write hc,read_write hr]
  exact (hv i).1.1

def entry {p : Radix.Code} {v : Cell d k → ℝ} (h : p.Represents v)
    (i : Cell d k) : Box :=
  let c := read p.data.c i
  let r := read p.data.r i
  ⟨v i,⟨((c-r:ℤ):ℚ)/(scale:ℚ)^p.deg,((c+r:ℤ):ℚ)/(scale:ℚ)^p.deg⟩,
    p.valid,fun hp => by
    have hu : (0:ℝ) < scale := by norm_num [scale]
    have ha := read_sound h hp i
    rw [Holds,abs_le] at ha
    simp only [QI.Holds,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_add,Rat.cast_sub,
      Int.cast_add,Int.cast_sub,div_le_iff₀ (pow_pos hu p.deg),le_div_iff₀ (pow_pos hu p.deg)]
    dsimp only [c,r]
    constructor <;> linarith only [ha.1,ha.2]⟩

end Radix.Code

open Radix

def BForm.cells (f : BForm d k) : Cell d k → ℝ :=
  channel f.real.c f.real.g f.real.m f.real.r

/-- A real quadratic majorant accompanied by an integer evaluation of all
of its coefficients. The definition of the source form is preserved. -/
structure PForm (d k : ℕ) where
  source : BForm d k
  code : Radix.Code
  sound : code.Represents source.cells

namespace PForm

def asForm (a : PForm d k) : BForm d k :=
  ⟨Radix.Code.entry a.sound (.inl 0),fun i => Radix.Code.entry a.sound (.inr (.inl i)),
   fun i j => Radix.Code.entry a.sound (.inr (.inr (.inl (i,j)))),
   fun i => Radix.Code.entry a.sound (.inr (.inr (.inr i))), a.source.symm⟩

@[simp] theorem asForm_real (a : PForm d k) : a.asForm.real = a.source.real := rfl

instance : Zero (PForm d k) := ⟨⟨0,0,by
  suffices (0 : BForm d k).cells = (fun _ => 0) by
    rw [this]; exact Radix.Code.represents_zero
  funext i
  rcases i with i | i | ⟨i,j⟩ | i <;> rfl⟩⟩

instance : Add (PForm d k) := ⟨fun a b => ⟨a.source+b.source,a.code+b.code,by
  suffices (a.source+b.source).cells = (fun i => a.source.cells i + b.source.cells i) by
    rw [this]; exact a.sound.add b.sound
  funext i
  rcases i with i | i | ⟨i,j⟩ | i <;> rfl⟩⟩

instance : Sub (PForm d k) := ⟨fun a b => ⟨a.source-b.source,a.code-b.code,by
  suffices (a.source-b.source).cells = (fun i => a.source.cells i - b.source.cells i) by
    rw [this]; exact a.sound.sub b.sound
  funext i
  rcases i with i | i | ⟨i,j⟩ | i <;> rfl⟩⟩

def const (x : Box) : PForm d k :=
  ⟨BForm.const x,Radix.Code.scalar x,Radix.Code.represents_scalar x⟩

def res (j : Fin k) : PForm d k :=
  ⟨BForm.res j,Radix.Code.res d j,by
    simp only [BForm.cells,BForm.real_res]
    exact Radix.Code.represents_res j⟩

def lin (v : Fin d → Box) : PForm d k :=
  ⟨BForm.lin v,Radix.Code.lin v,Radix.Code.represents_lin v⟩

def sq (v : Fin d → Box) : PForm d k :=
  ⟨BForm.sq v,Radix.Code.sq v,Radix.Code.represents_sq v⟩

def scale (w : Box) (a : PForm d k) : PForm d k :=
  ⟨BForm.scale w a.source,a.code.times w,by
    suffices (BForm.scale w a.source).cells = (fun i => w.x * a.source.cells i) by
      rw [this]; exact a.sound.times w
    funext i
    rcases i with i | i | ⟨i,j⟩ | i <;> rfl⟩

def total (f : Fin n → PForm d k) : PForm d k :=
  ⟨BForm.total (fun i => (f i).source),Radix.Code.total (fun i => (f i).code),by
    suffices (BForm.total (fun i => (f i).source)).cells =
        (fun j => ∑ i, (f i).source.cells j) by
      rw [this]; exact Radix.Code.represents_total _ _ fun i => (f i).sound
    funext i
    rcases i with i | i | ⟨i,j⟩ | i <;> rfl⟩

@[simp] theorem source_zero : (0 : PForm d k).source = 0 := rfl
@[simp] theorem source_add (a b : PForm d k) : (a+b).source = a.source+b.source := rfl
@[simp] theorem source_sub (a b : PForm d k) : (a-b).source = a.source-b.source := rfl
@[simp] theorem source_const (x : Box) : (const x : PForm d k).source = BForm.const x := rfl
@[simp] theorem source_res (j : Fin k) : (res j : PForm d k).source = BForm.res j := rfl
@[simp] theorem source_lin (v : Fin d → Box) : (lin v : PForm d k).source = BForm.lin v := rfl
@[simp] theorem source_sq (v : Fin d → Box) : (sq v : PForm d k).source = BForm.sq v := rfl
@[simp] theorem source_scale (w : Box) (a : PForm d k) :
    (scale w a).source = BForm.scale w a.source := rfl
@[simp] theorem source_total (f : Fin n → PForm d k) :
    (total f).source = BForm.total (fun i => (f i).source) := rfl

end PForm

end Erdos1045.Sine
