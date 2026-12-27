module

public import Diameter.MatrixSparse
public import Diameter.MatrixRegular
import Diameter.BuildGroup0016

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure

def Inside (I J : QI) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

instance (I J : QI) : Decidable (Inside I J) := by unfold Inside; infer_instance

def InRect (I J : CQI) : Prop := Inside I.re J.re ∧ Inside I.im J.im

instance (I J : CQI) : Decidable (InRect I J) := by unfold InRect; infer_instance

theorem InRect.holds {I J : CQI} {z : ℂ} (h : InRect I J) (hz : I.Holds z) : J.Holds z :=
  ⟨hz.1.weaken h.1, hz.2.weaken h.2⟩

/-- A table of regular-frame values and weights, independently checked
against the trigonometric enclosures before use in a matrix. -/
structure FrameData where
  w₁ : ℕ
  w₂ : ℕ
  u₁ : ℕ
  u₂ : ℕ
  ε : ℕ
  W : ℕ

namespace FrameData

variable {m : ℕ} [NeZero m]

def interval (a k : ℕ) : QI :=
  let v := signedDigit 80 a k
  ⟨((v - 2 : ℤ) : ℚ) / 10^20, ((v + 2 : ℤ) : ℚ) / 10^20⟩

def vertex (F : FrameData) (i : Fin (2*m)) : CQI :=
  ⟨interval F.w₁ i.val, interval F.w₂ i.val⟩

def middle (F : FrameData) (i : Fin m) : CQI :=
  ⟨interval F.u₁ i.val, interval F.u₂ i.val⟩

def rows (F : FrameData) (m : ℕ) [NeZero m] : RowBoxes m (Coord (2*m)) :=
  frameRows F.vertex F.middle (interval F.ε 0)

def sector (F : FrameData) (B : SectorBoxes m) : SectorBoxes m :=
  { B with W := fun i j => interval F.W (i.val - j.val) }

def Good (F : FrameData) (m t : ℕ) [NeZero m] : Prop :=
  (∀ i : Fin (2*m), InRect (Regular.vertices t i) (F.vertex i)) ∧
  (∀ i : Fin m, InRect (Regular.midpoints t i) (F.middle i)) ∧
  Inside (Regular.eps m t) (interval F.ε 0) ∧ (interval F.ε 0).Away ∧
  (∀ i : Fin m, 0 < i.val →
    Inside ((weights i 0 t).round Regular.den) (interval F.W i.val))

instance (F : FrameData) (m t : ℕ) [NeZero m] : Decidable (F.Good m t) := by
  unfold Good
  infer_instance

variable {F : FrameData} {t : ℕ}

theorem Good.rows (h : F.Good m t) :
    (F.rows m).Holds (Secant.rows Secant.grid Secant.mid (Secant.epsilon m)) :=
  frameRows_hold (fun i => (h.1 i).holds (Regular.vertices_hold t i))
    (fun i => (h.2.1 i).holds (Regular.midpoints_hold t i))
    ((Regular.eps_holds m t).weaken h.2.2.1) h.2.2.2.1

theorem Good.sector (h : F.Good m t) {s : Fin (2*m) → Bool} {τ δ a₀ v : ℚ}
    {D : SectorData m} (hs : (Regular.coefficients s t τ δ a₀ v).Holds D) :
    (F.sector (Regular.coefficients s t τ δ a₀ v)).Holds D := by
  refine ⟨hs.rho, hs.k, hs.chi, hs.alpha, ?_, hs.sign⟩
  intro i j hji
  let k : Fin m := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have he : weights k 0 t = weights i j t := by simp [weights, k]
  have ha := h.2.2.2.2 k (Nat.sub_pos_of_lt hji)
  rw [he] at ha
  exact (hs.W i j hji).weaken ha

end FrameData

end Erdos1045.SecantMatrix.Enclosure
