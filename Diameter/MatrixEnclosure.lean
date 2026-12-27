module

public import Diameter.MatrixComparison
public import Diameter.MatrixInterval
public import Diameter.IntervalComplex
import Diameter.BuildGroup0009

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure

abbrev Row (ι : Type*) := ι → QI
abbrev Table (ι : Type*) := ι → ι → QI

variable {ι κ : Type*}

/-- An enclosure for each entry of a row or a matrix. -/
def CoversRow (V : Row ι) (v : ι → ℝ) : Prop := ∀ i, (V i).Holds (v i)
def Covers (B : Table ι) (A : Mat ι) : Prop := ∀ i j, (B i j).Holds (A i j)

def rowScale (c : QI) (V : Row ι) : Row ι := fun i => c * V i

def scale (c : QI) (B : Table ι) : Table ι := fun i j => c * B i j

def rowSum (s : Finset κ) (V : κ → Row ι) : Row ι := fun i => QI.sum s (fun a => V a i)

def tableSum (s : Finset κ) (B : κ → Table ι) : Table ι :=
  fun i j => QI.sum s (fun a => B a i j)

def rowAffine (c : QI) (V : Row ι) : Row (Option ι)
  | none => c
  | some i => V i

def rowOuter (U V : Row ι) : Table ι := fun i j => U i * V j

def rowSquare (U : Row ι) : Table ι := rowOuter U U

def rowBlock (U V : Row ι) (r q t : QI) : Table ι :=
  scale r (rowSquare U) + scale q (rowOuter U V + rowOuter V U) + scale t (rowSquare V)

def tableBorder (c : QI) (V : Row ι) (B : Table ι) : Table (Option ι)
  | none, none => c
  | some i, none => (V i).scale (1/2)
  | none, some j => (V j).scale (1/2)
  | some i, some j => B i j

def tableSym (B : Table ι) : Table ι := fun i j => (B i j + B j i).scale (1/2)

variable {U V : Row ι} {u v : ι → ℝ} {B E : Table ι} {A F : Mat ι} {c : QI} {r : ℝ}

theorem CoversRow.add (hu : CoversRow U u) (hv : CoversRow V v) :
    CoversRow (U + V) (u + v) := fun i => (hu i).add (hv i)

theorem CoversRow.sub (hu : CoversRow U u) (hv : CoversRow V v) :
    CoversRow (U - V) (u - v) := fun i => (hu i).sub (hv i)

theorem CoversRow.smul (hc : c.Holds r) (hu : CoversRow U u) :
    CoversRow (rowScale c U) (r • u) := fun i => hc.mul (hu i)

theorem coversRow_sum {s : Finset κ} {W : κ → Row ι} {w : κ → ι → ℝ}
    (h : ∀ a ∈ s, CoversRow (W a) (w a)) : CoversRow (rowSum s W) (∑ a ∈ s, w a) := by
  intro i
  rw [Finset.sum_apply]
  exact QI.holds_sum fun a ha => h a ha i

theorem CoversRow.affine (hc : c.Holds r) (hu : CoversRow U u) :
    CoversRow (rowAffine c U) (SecantMatrix.affine r u) := by
  rintro (_ | i)
  · exact hc
  · exact hu i

theorem Covers.add (hb : Covers B A) (he : Covers E F) :
    Covers (B + E) (A + F) := fun i j => (hb i j).add (he i j)

theorem Covers.sub (hb : Covers B A) (he : Covers E F) :
    Covers (B - E) (A - F) := fun i j => (hb i j).sub (he i j)

theorem Covers.smul (hc : c.Holds r) (hb : Covers B A) :
    Covers (scale c B) (r • A) := fun i j => hc.mul (hb i j)

theorem covers_sum {s : Finset κ} {W : κ → Table ι} {w : κ → Mat ι}
    (h : ∀ a ∈ s, Covers (W a) (w a)) : Covers (tableSum s W) (∑ a ∈ s, w a) := by
  intro i j
  rw [Finset.sum_apply, Finset.sum_apply]
  exact QI.holds_sum fun a ha => h a ha i j

theorem CoversRow.outer (hu : CoversRow U u) (hv : CoversRow V v) :
    Covers (rowOuter U V) (SecantMatrix.outer u v) := fun i j => (hu i).mul (hv j)

theorem CoversRow.square (hu : CoversRow U u) :
    Covers (rowSquare U) (SecantMatrix.square u) := hu.outer hu

theorem covers_block {s t : QI} {q p : ℝ} (hu : CoversRow U u) (hv : CoversRow V v)
    (hc : c.Holds r) (hs : s.Holds q) (ht : t.Holds p) :
    Covers (rowBlock U V c s t) (block u v r q p) :=
  ((Covers.smul hc hu.square).add (Covers.smul hs ((hu.outer hv).add (hv.outer hu)))).add
    (Covers.smul ht hv.square)

theorem holds_half {x : ℝ} {I : QI} (h : I.Holds x) : (I.scale (1/2)).Holds (x/2) := by
  have ht := h.scale (1/2)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, show (1/2 : ℝ) * x = x/2 by ring] at ht
  exact ht

theorem Covers.border (hc : c.Holds r) (hu : CoversRow U u) (hb : Covers B A) :
    Covers (tableBorder c U B) (SecantMatrix.border r u A) := by
  rintro (_ | i) (_ | j)
  · exact hc
  · exact holds_half (hu j)
  · exact holds_half (hu i)
  · exact hb i j

theorem Covers.symm (hb : Covers B A) : Covers (tableSym B) (symmetrize A) :=
  fun i j => holds_half ((hb i j).add (hb j i))

/-- Checking these two rational inequalities needs no real arithmetic. -/
def Fits (I : QI) (c : ℤ) : Prop :=
  -1 ≤ 1000000000 * I.lo + c ∧ 1000000000 * I.hi + c ≤ 1

instance (I : QI) (c : ℤ) : Decidable (Fits I c) := by unfold Fits; infer_instance

theorem Fits.bound {I : QI} {x : ℝ} {c : ℤ} (h : Fits I c) (hx : I.Holds x) :
    |1000000000 * x + (c : ℝ)| ≤ 1 := by
  have hl : (((-1 : ℚ) : ℝ)) ≤ ((↑(1000000000 * I.lo + c : ℚ)) : ℝ) := Rat.cast_le.mpr h.1
  have hu : ((↑(1000000000 * I.hi + c : ℚ)) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr h.2
  norm_num at hl hu
  exact abs_le.mpr ⟨by linarith only [hl, hx.1], by linarith only [hu, hx.2]⟩

def FitsGrid {d : ℕ} (e : ι ≃ Fin d) (C : ℕ → ℕ → ℤ) (B : Table ι) : Prop :=
  ∀ i j, e j ≤ e i → Fits (B i j) (C (e i).val (e j).val)

instance {d : ℕ} [Fintype ι] (e : ι ≃ Fin d) (C : ℕ → ℕ → ℤ) (B : Table ι) :
    Decidable (FitsGrid e C B) := by unfold FitsGrid; infer_instance

theorem Covers.onGrid {d : ℕ} {e : ι ≃ Fin d} {C : ℕ → ℕ → ℤ}
    (hb : Covers B A) (h : FitsGrid e C B) : OnGrid e C A :=
  fun i j hji => (h i j hji).bound (hb i j)

theorem Covers.negative [Fintype ι] [DecidableEq ι] {Z : ι → κ → ℤ} [Fintype κ]
    {b : ℤ} (hb : Covers B A) (hs : ∀ i j, A i j = A j i)
    (hp : Passes Z (fun i j => scaledBounds b (B i j))) : NegDef A :=
  negDef_of_intervals hs hb hp

end Erdos1045.SecantMatrix.Enclosure
