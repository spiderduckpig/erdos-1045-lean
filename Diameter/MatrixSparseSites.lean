module

public import Diameter.MatrixSparsePair
public import Diameter.SecantReference

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Sparse

variable {m : ℕ} [NeZero m] {ι : Type*}

structure Sites (m : ℕ) (ι : Type*) where
  idx : ι → Fin m
  full : ι → Bool

def Sites.adj (s : Sites m ι) (p : ι) : Finset (Fin m) :=
  if s.full p then Finset.univ else {s.idx p, s.idx p - 1}

def flat (m : ℕ) [NeZero m] : Sites m (Coord (2*m)) where
  idx p := Secant.halfIndex p.1
  full _ := false

def Sites.shift (s : Sites m ι) : Sites m (Option ι) where
  idx p := p.elim 0 s.idx
  full p := p.elim true s.full

def Routed (idx : ι → Fin m) (x : Fin m → ι → ℝ) : Prop :=
  ∀ i p, idx p ≠ i → x i p = 0

structure Supported (s : Sites m ι) (U : Rows m ι) : Prop where
  R : Routed s.idx U.R
  T : Routed s.idx U.T
  Q : ∀ i p, i ∉ s.adj p → U.Q i p = 0
  P : ∀ i p, i ∉ s.adj p → U.P i p = 0

variable {s : Sites m ι} {U : Rows m ι}

theorem Supported.shift (h : Supported s U) (v : Fin m → ℝ) :
    Supported s.shift (U.shift v) where
  R := by
    rintro i (_ | p) hi
    · rfl
    · exact h.R i p hi
  T := by
    rintro i (_ | p) hi
    · rfl
    · exact h.T i p hi
  Q := by
    rintro i (_ | p) hi
    · rfl
    · exact h.Q i p hi
  P := by
    rintro i (_ | p) hi
    · exact (hi (by simp [Sites.shift, Sites.adj])).elim
    · exact h.P i p hi

theorem outside {i : Fin m} {p : ι} (h : i ∉ s.adj p) :
    s.idx p ≠ i ∧ s.idx p ≠ i + 1 := by
  rw [Sites.adj] at h
  split at h
  · exact (h (Finset.mem_univ _)).elim
  · constructor
    · intro he
      exact h (Finset.mem_insert.mpr (Or.inl he.symm))
    · intro he
      exact h (by simp [he])

theorem dir_zero {p : Coord (2*m)} {i : Fin m}
    (hi : Secant.halfIndex p.1 ≠ i) (b : Bool) :
    diff (Secant.slot i) (Secant.slot i + Word.half m) b p = 0 := by
  apply diff_zero
  · exact fun he => hi (by rw [he, Secant.halfIndex_slot])
  · exact fun he => hi (by rw [he, Secant.halfIndex_opposite, Secant.halfIndex_slot])

theorem center_zero {p : Coord (2*m)} {i : Fin m}
    (hi : i ∉ (flat m).adj p) (b : Bool) : Secant.centerRow i b p = 0 := by
  obtain ⟨h, k⟩ := outside hi
  change Secant.halfIndex p.1 ≠ i at h
  change Secant.halfIndex p.1 ≠ i + 1 at k
  have a : p.1 ≠ Secant.slot i :=
    fun he => h (by rw [he, Secant.halfIndex_slot])
  have b' : p.1 ≠ Secant.slot i + 1 :=
    fun he => k (by rw [he, Secant.halfIndex_next])
  have c : p.1 ≠ Secant.slot i + Word.half m :=
    fun he => h (by rw [he, Secant.halfIndex_opposite, Secant.halfIndex_slot])
  have d : p.1 ≠ Secant.slot i + 1 + Word.half m :=
    fun he => k (by rw [he, Secant.halfIndex_opposite, Secant.halfIndex_next])
  simp [Secant.centerRow, diff_zero _ b' a, diff_zero _ d c]

theorem supported (w : Fin (2*m) → ℂ) (u : Fin m → ℂ) (ε : ℝ) :
    Supported (flat m) (Secant.rows w u ε) where
  R := by
    intro i p hi
    change Secant.halfIndex p.1 ≠ i at hi
    simp [Secant.rows, dir_zero hi]
  T := by
    intro i p hi
    change Secant.halfIndex p.1 ≠ i at hi
    simp [Secant.rows, dir_zero hi]
  Q := by
    intro i p hi
    simp [Secant.rows, center_zero hi]
  P := by
    intro i p hi
    simp [Secant.rows, center_zero hi]

end Erdos1045.SecantMatrix.Fixed.Sparse
