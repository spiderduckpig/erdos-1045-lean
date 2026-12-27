module

public import Diameter.ProjectionJointSector
import Diameter.BuildAfterProjectionJointPrices

/-!
# Supports of measurements in the four groups of variables
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Fixed Sparse

variable {m : ℕ} [NeZero m]

def jointSites (m : ℕ) [NeZero m] : Sites m (Index m) where
  idx
    | .inl p => (Sparse.flat m).idx p
    | .inr (.inr (.inr i)) => i
    | _ => 0
  full
    | .inr (.inr (.inl _)) => true
    | _ => false

theorem jointSupported (m : ℕ) [NeZero m] : Supported (jointSites m) (jointRows m) := by
  have hs := Sparse.supported (m := m) Secant.grid Secant.mid (Secant.epsilon m)
  constructor
  · rintro i (p | p) h
    · exact hs.R i p h
    · rfl
  · rintro i (p | p) h
    · exact hs.T i p h
    · rfl
  · rintro i (p | p) h
    · exact hs.Q i p h
    · rfl
  · rintro i (p | p) h
    · exact hs.P i p h
    · rfl

theorem fRow_zero {p : Index m} {i : Fin m} (h : i ∉ (jointSites m).adj p) : fRow i p = 0 := by
  rcases p with p | p | b | j
  · simp [fRow,sRow]
  · simp [fRow,sRow]
  · simp [fRow,sRow]
  · have hj : j ≠ i := (outside h).1
    simp [fRow,sRow,hj]

theorem pRow_zero {p : Index m} {i : Fin m} (h : i ∉ (jointSites m).adj p) : pRow i p = 0 := by
  rcases p with p | p | b | j
  · rfl
  · rfl
  · simp [Sites.adj,jointSites] at h
  · rfl

theorem site_zero (w : Weights ℝ) (i : Fin m) (p q : Index m) (h : i ∉ (jointSites m).adj p) :
    site w i p q = 0 := by
  have hs := jointSupported m
  obtain ⟨a,b⟩ := outside h
  simp only [site, Pi.add_apply, Pi.smul_apply, smul_eq_mul, square, outer, omegaRow,
    Pi.sub_apply, hs.T i p a, hs.T _ p b, hs.R i p a, hs.R _ p b, hs.P i p h,
    hs.Q i p h, fRow_zero h, pRow_zero h, zero_mul, mul_zero, add_zero, sub_zero]

def yRowFixed (u : Coord (2*m) → Ball) : Index m → Ball := Sum.elim u 0

omit [NeZero m] in
theorem valid_yRow {u : Coord (2*m) → Ball} {v : Coord (2*m) → ℝ}
    (h : RowValid u v) : RowValid (yRowFixed u) (yRow v) := by
  rintro (p | p)
  · exact h p
  · exact zero _

def jointFrame (F : Enclosure.FrameData) (m : ℕ) [NeZero m] : Direct.Data m (Index m) :=
  let A := Direct.frame F m
  ⟨fun i => yRowFixed (A.R i), fun i => yRowFixed (A.T i),
    fun i => yRowFixed (A.Q i), fun i => yRowFixed (A.P i)⟩

theorem valid_jointFrame {F : Enclosure.FrameData} (hf : F.Good m 40) :
    Direct.Covers (jointFrame F m) (jointRows m) :=
  let h := Direct.frame_holds hf
  ⟨fun i => valid_yRow (h.R i), fun i => valid_yRow (h.T i),
    fun i => valid_yRow (h.Q i), fun i => valid_yRow (h.P i)⟩

end Erdos1045.SecantMatrix.Joint
