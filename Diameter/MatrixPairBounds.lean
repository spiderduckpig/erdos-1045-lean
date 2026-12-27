module

public import Diameter.MatrixEnclosure

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure

variable {n : ℕ} {ι : Type*}

theorem point_zero : (QI.point 0).Holds 0 := by simpa using QI.holds_point 0
theorem point_one : (QI.point 1).Holds 1 := by simpa using QI.holds_point 1
theorem point_two : (QI.point 2).Holds 2 := by norm_num [QI.Holds, QI.point]

theorem holds_quarter {x : ℝ} {I : QI} (h : I.Holds x) : (I.scale (1/4)).Holds (x/4) := by
  have ht := h.scale (1/4)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, show (1/4 : ℝ) * x = x/4 by ring] at ht
  exact ht

def unitRow (i : Fin n) (b : Bool) (p : Coord n) : QI :=
  if p = (i,b) then QI.point 1 else QI.point 0

def component (i j : Fin n) (b : Bool) : Row (Coord n) := unitRow i b - unitRow j b

def pairTable (i j : Fin n) (r q t : QI) : Table (Coord n) :=
  rowBlock (component i j false) (component i j true) r q t

theorem covers_unitRow (i : Fin n) (b : Bool) : CoversRow (unitRow i b) (axis i b) := by
  intro p
  unfold unitRow axis
  split
  · exact point_one
  · exact point_zero

theorem covers_component (i j : Fin n) (b : Bool) : CoversRow (component i j b) (diff i j b) :=
  (covers_unitRow i b).sub (covers_unitRow j b)

theorem covers_pairTable (i j : Fin n) {R Q T : QI} {r q t : ℝ}
    (hr : R.Holds r) (hq : Q.Holds q) (ht : T.Holds t) :
    Covers (pairTable i j R Q T) (pair i j r q t) :=
  covers_block (covers_component i j false) (covers_component i j true) hr hq ht

/-- Input boxes for the reference, the unordered-pair secants, and the
contact multipliers. No approximate matrix entries are inputs here. -/
structure PairData (n : ℕ) (ι : Type*) where
  z : Fin n → CQI
  L : Fin n → Fin n → QI
  K : Fin n → Fin n → QI
  lam : ι → QI

namespace PairData

/-- The only division test needed by the pair matrices. -/
def Separated (B : PairData n ι) : Prop :=
  ∀ i j, j < i → (B.z i - B.z j).normSq.Away

instance (B : PairData n ι) : Decidable B.Separated := by unfold Separated; infer_instance

structure Holds (B : PairData n ι) (z : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (lam : ι → ℝ) : Prop where
  z_mem : ∀ i, (B.z i).Holds (z i)
  L_mem : ∀ i j, j < i → (B.L i j).Holds (L i j)
  K_mem : ∀ i j, j < i → (B.K i j).Holds (K i j)
  lam_mem : ∀ a, (B.lam a).Holds (lam a)
  away : B.Separated

def inv (B : PairData n ι) (i j : Fin n) : CQI := (B.z i - B.z j)⁻¹

def chord (B : PairData n ι) (e : ι → Fin n × Fin n) (a : ι) : CQI :=
  B.z (e a).1 - B.z (e a).2

def secantBlock (B : PairData n ι) (i j : Fin n) : Table (Coord n) :=
  let a := (B.inv i j).re
  let b := (B.inv i j).im
  pairTable i j (-B.L i j * a * a + B.K i j * b * b)
    ((B.L i j + B.K i j) * a * b) (B.K i j * a * a - B.L i j * b * b)

def secantRow (B : PairData n ι) (i j : Fin n) : Row (Coord n) :=
  rowScale (QI.point 2 * (B.inv i j).re) (component i j false) -
    rowScale (QI.point 2 * (B.inv i j).im) (component i j true)

def edgeBlock (B : PairData n ι) (e : ι → Fin n × Fin n) (a : ι) : Table (Coord n) :=
  pairTable (e a).1 (e a).2 ((B.lam a).scale (1/4)) (QI.point 0) ((B.lam a).scale (1/4))

def edgeRow (B : PairData n ι) (e : ι → Fin n × Fin n) (a : ι) : Row (Coord n) :=
  rowScale ((B.lam a * (B.chord e a).re).scale (1/2)) (component (e a).1 (e a).2 false) +
    rowScale ((B.lam a * (B.chord e a).im).scale (1/2)) (component (e a).1 (e a).2 true)

variable {B : PairData n ι} {z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ} {lam : ι → ℝ}

theorem Holds.inv (h : B.Holds z L K lam) {i j : Fin n} (hij : j < i) :
    (B.inv i j).Holds ((z i - z j)⁻¹) :=
  ((h.z_mem i).sub (h.z_mem j)).inv (h.away i j hij)

theorem Holds.chord (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) (a : ι) :
    (B.chord e a).Holds (Secant.chord z e a) :=
  (h.z_mem _).sub (h.z_mem _)

theorem Holds.secantBlock (h : B.Holds z L K lam) {i j : Fin n} (hij : j < i) :
    Covers (B.secantBlock i j) (logBlock z L K i j) := by
  obtain ⟨ha, hb⟩ := h.inv hij
  have hl := h.L_mem i j hij
  have hk := h.K_mem i j hij
  exact covers_pairTable i j (((hl.neg.mul ha).mul ha).add ((hk.mul hb).mul hb))
    (((hl.add hk).mul ha).mul hb) (((hk.mul ha).mul ha).sub ((hl.mul hb).mul hb))

theorem Holds.secantRow (h : B.Holds z L K lam) {i j : Fin n} (hij : j < i) :
    CoversRow (B.secantRow i j) (logRow z i j) :=
  (CoversRow.smul (point_two.mul (h.inv hij).1) (covers_component i j false)).sub
    (CoversRow.smul (point_two.mul (h.inv hij).2) (covers_component i j true))

theorem Holds.edgeBlock (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) (a : ι) :
    Covers (B.edgeBlock e a) (contactBlock e lam a) :=
  covers_pairTable _ _ (holds_quarter (h.lam_mem a)) point_zero (holds_quarter (h.lam_mem a))

theorem Holds.edgeRow (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) (a : ι) :
    CoversRow (B.edgeRow e a) (contactRow z e lam a) :=
  (CoversRow.smul (holds_half ((h.lam_mem a).mul (h.chord e a).1))
    (covers_component (e a).1 (e a).2 false)).add
  (CoversRow.smul (holds_half ((h.lam_mem a).mul (h.chord e a).2))
    (covers_component (e a).1 (e a).2 true))

variable [Fintype ι]

def homogeneous (B : PairData n ι) (e : ι → Fin n × Fin n) : Table (Coord n) :=
  tableSum Finset.univ (fun i => tableSum (Finset.Iio i) (B.secantBlock i)) -
    tableSum Finset.univ (B.edgeBlock e)

def linear (B : PairData n ι) (e : ι → Fin n × Fin n) : Row (Coord n) :=
  rowSum Finset.univ (fun i => rowSum (Finset.Iio i) (B.secantRow i)) -
    rowSum Finset.univ (B.edgeRow e)

def contact (B : PairData n ι) (e : ι → Fin n × Fin n) : QI :=
  QI.sum Finset.univ fun a => B.lam a * ((B.chord e a).normSq.scale (1/4) - QI.point 1)

/-- `gap` encloses the absolute log product of the reference minus the target. -/
def polynomial (B : PairData n ι) (e : ι → Fin n × Fin n) (gap : QI) :
    Table (Option (Coord n)) :=
  tableBorder (gap - B.contact e) (B.linear e) (B.homogeneous e)

theorem Holds.homogeneous (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) :
    Covers (B.homogeneous e) (homMatrix z L K e lam) := by
  apply Covers.sub
  · exact covers_sum fun i _ => covers_sum fun j hj => h.secantBlock (Finset.mem_Iio.mp hj)
  · exact covers_sum fun a _ => h.edgeBlock e a

theorem Holds.linear (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) :
    CoversRow (B.linear e) (linearRow z e lam) := by
  apply CoversRow.sub
  · exact coversRow_sum fun i _ => coversRow_sum fun j hj => h.secantRow (Finset.mem_Iio.mp hj)
  · exact coversRow_sum fun a _ => h.edgeRow e a

theorem Holds.contact (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) :
    (B.contact e).Holds (Secant.contact z e lam) :=
  QI.holds_sum fun a _ => (h.lam_mem a).mul ((holds_quarter (h.chord e a).sq_norm).sub point_one)

theorem Holds.polynomial (h : B.Holds z L K lam) (e : ι → Fin n × Fin n)
    {gap : QI} {t : ℝ} (hg : gap.Holds (Real.log (Δ z) - t)) :
    Covers (B.polynomial e gap) (polyMatrix z L K e lam t) :=
  Covers.border (hg.sub (h.contact e)) (h.linear e) (h.homogeneous e)

end PairData

end Erdos1045.SecantMatrix.Enclosure
