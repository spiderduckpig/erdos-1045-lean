module

public import Diameter.MatrixFast

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

open Enclosure

theorem Holds.nat_mul {a : Ball} {s x : ℝ} (h : Holds a s x) (m : ℕ) :
    Holds ⟨(m : ℤ) * a.c, (m : ℤ) * a.r⟩ s (m * x) := by
  simp only [Holds, Int.cast_mul, Int.cast_natCast, mul_left_comm s (m : ℝ),
    ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

namespace Direct

structure Data (m : ℕ) (ι : Type*) where
  R : Fin m → ι → Ball
  T : Fin m → ι → Ball
  Q : Fin m → ι → Ball
  P : Fin m → ι → Ball

variable {n m : ℕ} {ι : Type*}

structure Covers (V : Data m ι) (U : Rows m ι) : Prop where
  R : ∀ i, RowValid (V.R i) (U.R i)
  T : ∀ i, RowValid (V.T i) (U.T i)
  Q : ∀ i, RowValid (V.Q i) (U.Q i)
  P : ∀ i, RowValid (V.P i) (U.P i)

def aff (c : Ball) (u : ι → Ball) : Option ι → Ball
  | none => c
  | some i => u i

theorem valid_aff {a : Ball} {r : ℝ} {v : ι → Ball} {x : ι → ℝ}
    (ha : Holds a scale r) (hv : RowValid v x) : RowValid (aff a v) (affine r x) := by
  rintro (_ | i)
  · exact ha
  · exact hv i

def Data.shift (V : Data m ι) (p : Fin m → Ball) : Data m (Option ι) where
  R i := aff 0 (V.R i)
  T i := aff 0 (V.T i)
  Q i := aff 0 (V.Q i)
  P i := aff (p i) (V.P i)

theorem Covers.shift {V : Data m ι} {U : Rows m ι} {P : Fin m → Ball} {p : Fin m → ℝ}
    (h : Covers V U) (hp : RowValid P p) : Covers (V.shift P) (U.shift p) :=
  ⟨fun j => valid_aff (zero _) (h.R j), fun j => valid_aff (zero _) (h.T j),
    fun j => valid_aff (zero _) (h.Q j), fun j => valid_aff (hp j) (h.P j)⟩

def dir (i j : Fin n) (u v : Ball) (p : Coord n) : Ball :=
  let a := if p.2 then v else u
  (if p.1 = i then a else 0) - (if p.1 = j then a else 0)

theorem valid_dir (i j : Fin n) {u v : Ball} {x y : ℝ}
    (hu : Holds u scale x) (hv : Holds v scale y) :
    RowValid (dir i j u v) (x • diff i j false + y • diff i j true) := by
  rintro ⟨p,b⟩
  have ht {a : Ball} {z : ℝ} (h : Holds a scale z) (k : Fin n) :
      Holds (if p = k then a else 0) scale (z * (if p = k then 1 else 0)) := by
    split
    · rw [mul_one]
      exact h
    · rw [mul_zero]
      exact zero _
  cases b
  · simpa [diff, axis, dir, mul_sub] using (ht hu i).sub (ht hu j)
  · simpa [diff, axis, dir, mul_sub] using (ht hv i).sub (ht hv j)

variable [NeZero m]

def center (i : Fin m) (u v : Ball) : Coord (2*m) → Ball :=
  dir (Secant.slot i + 1) (Secant.slot i) u v +
    dir (Secant.slot i + 1 + Word.half m) (Secant.slot i + Word.half m) u v

theorem valid_center (i : Fin m) {u v : Ball} {x y : ℝ}
    (hu : Holds u scale (x/2)) (hv : Holds v scale (y/2)) :
    RowValid (center i u v) (x • Secant.centerRow i false + y • Secant.centerRow i true) := by
  intro p
  have h := (valid_dir (Secant.slot i + 1) (Secant.slot i) hu hv p).add
    (valid_dir (Secant.slot i + 1 + Word.half m) (Secant.slot i + Word.half m) hu hv p)
  simp only [center, Secant.centerRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  convert h using 1
  first | rfl | ring

def frame (F : FrameData) (m : ℕ) [NeZero m] : Data m (Coord (2*m)) where
  R i := dir (Secant.slot i) (Secant.slot i + Word.half m)
    (-quantize ((F.vertex (Secant.slot i)).re.scale (1/2)))
    (-quantize ((F.vertex (Secant.slot i)).im.scale (1/2)))
  T i := dir (Secant.slot i) (Secant.slot i + Word.half m)
    (-quantize ((F.vertex (Secant.slot i)).im.scale (1/2)))
    (quantize ((F.vertex (Secant.slot i)).re.scale (1/2)))
  Q i := center i
    (quantize (((F.middle i).re / FrameData.interval F.ε 0).scale (1/2)))
    (quantize (((F.middle i).im / FrameData.interval F.ε 0).scale (1/2)))
  P i := center i
    (-quantize (((F.middle i).im / FrameData.interval F.ε 0).scale (1/2)))
    (quantize (((F.middle i).re / FrameData.interval F.ε 0).scale (1/2)))

theorem frame_holds {F : FrameData} {t : ℕ} (h : F.Good m t) :
    Covers (frame F m) (Secant.rows Secant.grid Secant.mid (Secant.epsilon m)) := by
  have hw := fun i => (h.1 i).holds (Regular.vertices_hold t i)
  have hu := fun i => (h.2.1 i).holds (Regular.midpoints_hold t i)
  have he := (Regular.eps_holds m t).weaken h.2.2.1
  have hs := h.2.2.2.1
  constructor
  · intro i
    simp only [frame, Secant.rows, neg_div, sub_eq_add_neg, ← neg_smul]
    exact valid_dir _ _ (quantize_holds (holds_half (hw _).1)).neg
      (quantize_holds (holds_half (hw _).2)).neg
  · intro i
    simp only [frame, Secant.rows, neg_div]
    exact valid_dir _ _ (quantize_holds (holds_half (hw _).2)).neg
      (quantize_holds (holds_half (hw _).1))
  · intro i
    exact valid_center _ (quantize_holds (holds_half ((hu _).1.div he hs)))
      (quantize_holds (holds_half ((hu _).2.div he hs)))
  · intro i
    apply valid_center
    · rw [neg_div, neg_div]
      exact (quantize_holds (holds_half ((hu _).2.div he hs))).neg
    · exact quantize_holds (holds_half ((hu _).1.div he hs))

end Direct

end Erdos1045.SecantMatrix.Fixed
