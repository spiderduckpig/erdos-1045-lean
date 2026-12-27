module

public import Diameter.MatrixJointIndex
public import Diameter.MatrixDirectSector

/-!
# Fixed precision rows for the half-periodic center constraints
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Enclosure Fixed
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {F : FrameData}

def amplitudeBox (F : FrameData) (m : ℕ) : QI :=
  QI.scale 2 (QI.point 1 - Regular.cos m 40) / FrameData.interval F.ε 0

theorem amplitudeBox_holds (hf : F.Good m 40) :
    (amplitudeBox F m).Holds (Secant.Joint.amp m) := by
  have he := (Regular.eps_holds m 40).weaken hf.2.2.1
  have h := (((QI.holds_point 1).sub (Regular.phase_first m 40).1).scale 2).div he hf.2.2.2.1
  rw [Rat.cast_ofNat, Rat.cast_one, ← Secant.amplitude m,
    mul_div_cancel_left₀ _ (Secant.epsilon_pos m).ne'] at h
  exact h

def fRowFixed (F : FrameData) (i : Fin m) : Index m → Ball
  | .inr (.inr (.inr j)) => if j = i then quantize (amplitudeBox F m) else 0
  | _ => 0

def pRowFixed (F : FrameData) (i : Fin m) : Index m → Ball
  | .inr (.inr (.inl b)) =>
    if b then quantize ((F.middle i).re.scale 2) else quantize ((F.middle i).im.scale 2)
  | _ => 0

theorem valid_fRow (hf : F.Good m 40) (i : Fin m) :
    RowValid (fRowFixed F i) (fRow i) := by
  rintro (p | p | b | j)
  · simpa only [fRow, sRow, Sum.elim_inl, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mul_zero, fRowFixed] using (zero scale)
  · simpa only [fRow, sRow, Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, mul_zero, fRowFixed] using (zero scale)
  · simpa only [fRow, sRow, Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, mul_zero, fRowFixed] using (zero scale)
  · simp only [fRow, sRow, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, fRowFixed]
    by_cases he : j = i
    · rw [ite_eq_left he, ite_eq_left he, mul_one]
      exact quantize_holds (amplitudeBox_holds hf)
    · rw [ite_eq_right he, ite_eq_right he, mul_zero]
      exact zero _

theorem valid_pRow (hf : F.Good m 40) (i : Fin m) :
    RowValid (pRowFixed F i) (pRow i) := by
  rintro (p | p | b | j)
  · exact zero _
  · exact zero _
  · have hu := (hf.2.1 i).holds (Regular.midpoints_hold 40 i)
    cases b
    · simpa [pRowFixed, pRow, gRow] using quantize_holds (hu.2.scale 2)
    · simpa [pRowFixed, pRow, gRow] using quantize_holds (hu.1.scale 2)
  · exact zero _

def xRowFixed (u : Coord m → Ball) : Index m → Ball :=
  Sum.elim 0 (Sum.elim u 0)

omit [NeZero m] in
theorem valid_xRow {u : Coord m → Ball} {v : Coord m → ℝ} (h : RowValid u v) :
    RowValid (xRowFixed u) (xRow v) := by
  rintro (p | p | p | p)
  · exact zero _
  · exact h p
  · exact zero _
  · exact zero _

noncomputable def moveRe (i : Fin m) : Index m → ℝ :=
  xRow (((Secant.mid i).re / Secant.epsilon m) • diff (i+1) i false +
    ((Secant.mid i).im / Secant.epsilon m) • diff (i+1) i true) - fRow i

noncomputable def moveIm (i : Fin m) : Index m → ℝ :=
  xRow ((-((Secant.mid i).im / Secant.epsilon m)) • diff (i+1) i false +
    ((Secant.mid i).re / Secant.epsilon m) • diff (i+1) i true) - pRow i

def moveReFixed (F : FrameData) (i : Fin m) : Index m → Ball :=
  xRowFixed (Direct.dir (i+1) i
    (quantize ((F.middle i).re / FrameData.interval F.ε 0))
    (quantize ((F.middle i).im / FrameData.interval F.ε 0))) - fRowFixed F i

def moveImFixed (F : FrameData) (i : Fin m) : Index m → Ball :=
  xRowFixed (Direct.dir (i+1) i
    (-quantize ((F.middle i).im / FrameData.interval F.ε 0))
    (quantize ((F.middle i).re / FrameData.interval F.ε 0))) - pRowFixed F i

theorem valid_moveRe (hf : F.Good m 40) (i : Fin m) :
    RowValid (moveReFixed F i) (moveRe i) := by
  have he := (Regular.eps_holds m 40).weaken hf.2.2.1
  have hu := (hf.2.1 i).holds (Regular.midpoints_hold 40 i)
  exact (valid_xRow (Direct.valid_dir (i+1) i (quantize_holds (hu.1.div he hf.2.2.2.1))
    (quantize_holds (hu.2.div he hf.2.2.2.1)))).sub (valid_fRow hf i)

theorem valid_moveIm (hf : F.Good m 40) (i : Fin m) :
    RowValid (moveImFixed F i) (moveIm i) := by
  have he := (Regular.eps_holds m 40).weaken hf.2.2.1
  have hu := (hf.2.1 i).holds (Regular.midpoints_hold 40 i)
  exact (valid_xRow (Direct.valid_dir (i+1) i (quantize_holds (hu.2.div he hf.2.2.2.1)).neg
    (quantize_holds (hu.1.div he hf.2.2.2.1)))).sub (valid_pRow hf i)

end Erdos1045.SecantMatrix.Joint
