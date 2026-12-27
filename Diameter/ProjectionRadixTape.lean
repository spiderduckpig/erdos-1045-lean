module

public import Diameter.ProjectionRadixRows
public import Diameter.SaturationPackForm
import Diameter.BuildAfterSaturationPackCache

/-!
# Reading the packed quadratic budget on an integer grid

The sign test treats all the remainder prices together. The augmented
matrix doubles the common denominator to account for its linear term.
The corrected Hessian uses the common denominator multiplied by 10000.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open SecantMatrix SecantMatrix.Fixed

namespace Integral

variable {d k : ℕ}

structure Tape where
  c : ℤ
  r : ℤ
  s : ℕ

def Tape.cell (P : Tape) (j : ℕ) : Ball :=
  ⟨Packed.read Radix.base P.c j - Radix.bias, Packed.read Radix.base P.r j - Radix.bias⟩

def Tape.nonpos (P : Tape) (d k : ℕ) : Bool :=
  allRows (fun i =>
    let a := P.cell (1+(d+(d*d+i)))
    decide (a.c + a.r ≤ 0)) k

def Tape.tiny (P : Tape) (i : ℕ) : Bool :=
  let a := P.cell (1+i)
  decide ((|a.c| + a.r) * 100000 ≤ (P.s:ℤ))

def times (n : ℕ) (a : Ball) : Ball := ⟨n*a.c,n*a.r⟩

def ofInterval (s : ℕ) (w : QI) : Ball :=
  let l := w.floorLo s
  ⟨l,w.ceilHi s-l⟩

def Tape.aug (P : Tape) (d : ℕ) (w : QI) : ℕ → ℕ → Ball
  | 0,0 => times 2 (P.cell 0) - ofInterval (2*P.s) w
  | i+1,0 | 0,i+1 => P.cell (1+i)
  | i+1,j+1 => times 2 (P.cell (1+(d+(j+d*i))))

def Tape.diag (P : Tape) (d i j : ℕ) : Ball :=
  let v := times 10000 (P.cell (1+(d+(j+d*i))))
  if i = j then v + ⟨P.s,0⟩ else v

theorem times_sound {a : Ball} {s : ℕ} {x : ℝ} (n : ℕ) (ha : Holds a s x) :
    Holds (times n a) (↑(n*s : ℕ)) x := by
  rw [Holds,times]
  simp only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,← mul_sub,abs_mul,
    Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem ofInterval_sound {x : ℝ} {w : QI} (s : ℕ) (hw : w.Holds x) :
    Holds (ofInterval s w) s x := by
  obtain ⟨hl,hu⟩ := hw.scaled s
  simp only [ofInterval,Holds,Int.cast_sub,abs_le]
  rw [mul_comm (s:ℝ)]
  constructor <;> linarith only [hl,hu]

theorem half_sound {a : Ball} {s : ℕ} {x : ℝ} (ha : Holds a s x) :
    Holds a (↑(2*s : ℕ)) (x/2) := by
  rw [Holds,Nat.cast_mul,Nat.cast_ofNat,show 2 * (s:ℝ) * (x/2) = s*x by ring]
  exact ha

end Integral

namespace PForm

open Integral

variable {d k : ℕ}

def tape (a : PForm d k) : Tape :=
  let p := a.code
  let offset := Packed.encode Radix.base (Radix.width d k) (fun _ => Radix.bias)
  ⟨p.data.c + offset,p.data.r + offset,Fixed.scale ^ p.deg⟩

def losing_fast (a : PForm d k) (w : Box) (Z : ℕ → ℕ → ℤ) (b t : ℕ) : Bool :=
  a.code.valid && w.ok && a.tape.nonpos d k &&
    rows (d+1) (2*a.tape.s) (a.tape.aug d w.q) Z b t

def winning_fast (a : PForm d k) (i j : Fin d) (Z : ℕ → ℕ → ℤ) (b t : ℕ) : Bool :=
  a.code.valid && a.tape.nonpos d k && a.tape.tiny i.val && a.tape.tiny j.val &&
    rows d (10000*a.tape.s) (a.tape.diag d) Z b t

theorem scale_pos (a : PForm d k) : 0 < a.tape.s :=
  pow_pos (by decide : 0 < Fixed.scale) _

variable {a : PForm d k}

theorem cell_sound (ha : a.code.valid = true) (i : Radix.Cell d k) :
    Holds (a.tape.cell (Radix.order d k i).val) a.tape.s (a.source.cells i) := by
  change Holds ⟨Radix.read a.code.data.c i,Radix.read a.code.data.r i⟩
    (↑(Fixed.scale ^ a.code.deg : ℕ)) (a.source.cells i)
  rw [Nat.cast_pow]
  exact Radix.Code.read_sound a.sound ha i

theorem const_sound (ha : a.code.valid = true) :
    Holds (a.tape.cell 0) a.tape.s a.asForm.real.c :=
  cell_sound ha (.inl 0)

theorem lin_sound (ha : a.code.valid = true) (i : Fin d) :
    Holds (a.tape.cell (1+i.val)) a.tape.s (a.asForm.real.g i) :=
  cell_sound ha (.inr (.inl i))

theorem mat_sound (ha : a.code.valid = true) (i j : Fin d) :
    Holds (a.tape.cell (1+(d+(j.val+d*i.val)))) a.tape.s (a.asForm.real.m i j) :=
  cell_sound ha (.inr (.inr (.inl (i,j))))

theorem rem_sound (ha : a.code.valid = true) (i : Fin k) :
    Holds (a.tape.cell (1+(d+(d*d+i.val)))) a.tape.s (a.asForm.real.r i) :=
  cell_sound ha (.inr (.inr (.inr i)))

theorem nonpos_sound (ha : a.code.valid = true) (hn : a.tape.nonpos d k = true) (i : Fin k) :
    a.asForm.real.r i ≤ 0 := by
  let v := a.tape.cell (1+(d+(d*d+i.val)))
  have hv : (v.c:ℝ) + v.r ≤ 0 := by
    exact_mod_cast (show v.c + v.r ≤ 0 from of_decide_eq_true (allRows_sound hn i.val i.isLt))
  have hh : (a.tape.s:ℝ)*a.asForm.real.r i - v.c ≤ v.r :=
    (abs_le.mp (rem_sound ha i)).2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr a.scale_pos : (0:ℝ) < a.tape.s)
  rw [mul_zero]
  linarith only [hh,hv]

theorem tiny_sound (ha : a.code.valid = true) {i : Fin d} (hn : a.tape.tiny i.val = true) :
    |a.asForm.real.g i| ≤ 1/100000 := by
  let v := a.tape.cell (1+i.val)
  have hv : (|(v.c:ℝ)| + v.r)*100000 ≤ (a.tape.s:ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (|v.c| + v.r)*100000 ≤ (a.tape.s:ℤ) from of_decide_eq_true hn)
  have hh : |(a.tape.s:ℝ)*a.asForm.real.g i - v.c| ≤ v.r := lin_sound ha i
  have he := abs_add_le ((a.tape.s:ℝ)*a.asForm.real.g i - v.c) (v.c:ℝ)
  rw [sub_add_cancel,abs_mul,Nat.abs_cast] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr a.scale_pos : (0:ℝ) < a.tape.s)
  linarith only [hv,hh,he]

end PForm
end Erdos1045.Sine
