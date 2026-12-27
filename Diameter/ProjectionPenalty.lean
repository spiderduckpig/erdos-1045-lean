module

public import Diameter.ProjectionPenaltyForm

/-!
# Sparse enclosure of the penalty matrix

A coordinate of the center field contributes only to its two incident
differences. A sign coordinate contributes at just one site.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Enclosure Fixed

variable {m : ℕ} [NeZero m] {F : FrameData}

def moveSites : Index m → Finset (Fin m)
  | .inl _ => ∅
  | .inr (.inl p) => {p.1,p.1-1}
  | .inr (.inr (.inl _)) => Finset.univ
  | .inr (.inr (.inr i)) => {i}

theorem move_outside {i : Fin m} {p : Index m} (h : i ∉ moveSites p) :
    moveRe i p = 0 ∧ moveIm i p = 0 := by
  rcases p with p | p | b | j
  · simp [moveRe,moveIm,xRow,fRow,pRow,gRow,sRow]
  · simp only [moveSites, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    have hi : p.1 ≠ i + 1 := by
      intro he
      exact h.2 (by rw [he,add_sub_cancel_right])
    have hj := Ne.symm h.1
    simp [moveRe,moveIm,xRow,fRow,pRow,gRow,sRow, Sparse.diff_zero _ hi hj]
  · simp [moveSites] at h
  · have hj : j ≠ i := by simpa [moveSites,ne_comm] using h
    simp [moveRe,moveIm,xRow,fRow,pRow,gRow,sRow,hj]

theorem penalty_sites (a : ℚ) (i : Fin m) (p q : Index m) (h : penaltyTerm a i p q ≠ 0) :
    i ∈ moveSites p ∩ moveSites q := by
  apply Finset.mem_inter.mpr
  constructor
  · by_contra he
    obtain ⟨hr,hi⟩ := move_outside he
    exact h (by simp [penaltyTerm,square,outer,hr,hi])
  · by_contra he
    obtain ⟨hr,hi⟩ := move_outside he
    exact h (by simp [penaltyTerm,square,outer,hr,hi])

def penaltySum (F : FrameData) (m : ℕ) [NeZero m] (a : ℚ) : FTable (Index m) :=
  fun p q => sum (moveSites p ∩ moveSites q) (fun i =>
    weighted (QI.point a) (moveReFixed F i) p q + weighted (QI.point a) (moveImFixed F i) p q)

theorem valid_penaltySum (hf : F.Good m 40) (a : ℚ) :
    Valid (penaltySum F m a) (∑ i : Fin m, penaltyTerm a i) := by
  intro p q
  simp only [Finset.sum_apply]
  refine Sparse.holds_subset (fun i => ?_) (fun i => penalty_sites a i p q)
  exact ((valid_weighted (QI.holds_point a) (valid_moveRe hf i)) p q).add
    ((valid_weighted (QI.holds_point a) (valid_moveIm hf i)) p q)

def translationFixed (m : ℕ) (b : Bool) : FTable (Index m) :=
  weighted (QI.point 1) (xRowFixed (Direct.trans m b))

omit [NeZero m] in
theorem valid_translationFixed (m : ℕ) (b : Bool) :
    Valid (translationFixed m b) (square (xRow (translation m b))) := by
  have h := valid_weighted (QI.holds_point 1) (valid_xRow (Direct.valid_trans (n := m) b))
  rwa [Rat.cast_one,one_smul] at h

def penaltyFixed (F : FrameData) (m : ℕ) [NeZero m] (a : ℚ) : FTable (Index m) :=
  translationFixed m false + translationFixed m true + penaltySum F m a

theorem valid_penalty (hf : F.Good m 40) (a : ℚ) :
    Valid (penaltyFixed F m a) (penalty m a) :=
  ((valid_translationFixed m false).add (valid_translationFixed m true)).add
    (valid_penaltySum hf a)

end Erdos1045.SecantMatrix.Joint
