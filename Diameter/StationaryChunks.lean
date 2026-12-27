module

public import Diameter.StationarySparse
public import Diameter.MatrixPackedCheck
import Diameter.BuildAfterStationaryPacked

/-! # Composable segments for independent integer checks -/

@[expose] public section

namespace Erdos1045.Stationary.Grid

open SecantMatrix (allRows allRows_sound)
open SecantMatrix.Packed (allRows_iff)

def Segment (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < hi → f k = true

theorem Segment.checked {f : ℕ → Bool} {lo hi : ℕ}
    (h : allRows (fun k => f (lo + k)) (hi-lo) = true) : Segment f lo hi := by
  intro k hk hu
  simpa only [Nat.add_sub_of_le hk] using allRows_sound h (k-lo) (by omega)

theorem Segment.join {f : ℕ → Bool} {lo mid hi : ℕ} (a : Segment f lo mid)
    (b : Segment f mid hi) : Segment f lo hi :=
  fun k hl hu => if h : k < mid then a k hl h else b k (le_of_not_gt h) hu

theorem Segment.finish {f : ℕ → Bool} {d : ℕ} (h : Segment f 0 d) : allRows f d = true :=
  allRows_iff.mpr (fun k hk => h k (Nat.zero_le _) hk)

def fromNumber (n t : ℕ) : Idx n :=
  if h : t < 2*n then .inl (⟨t/2, by omega⟩, decide (t % 2 = 1))
  else if h : t < 3*n then .inr (.inl ⟨t-2*n, by omega⟩)
  else if h : t < 3*n + 3 then .inr (.inr ⟨t-3*n, by omega⟩)
  else .inr (.inr 0)

variable {n : ℕ}

theorem fromNumber_number (i : Idx n) : fromNumber n (number i) = i := by
  rcases i with ⟨i, _ | _⟩ | (i | i) <;> simp only [fromNumber, number, Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> try omega
  all_goals simp [Fin.ext_iff] <;> omega

theorem onFin_complete {p : Fin n → Bool} (h : ∀ i, p i = true) : onFin p = true := by
  rw [onFin, allRows_iff]
  intro t ht
  simp only [dite_eq_left ht, h]

theorem onIdx_complete {p : Idx n → Bool} (h : ∀ i, p i = true) : onIdx p = true := by
  simp only [onIdx, Bool.and_eq_true]
  exact ⟨⟨onFin_complete (fun _ => by simp [h]), onFin_complete (fun _ => h _)⟩,
    onFin_complete (fun _ => h _)⟩

def sampleColumn (e : Edges n) (r : Rows n) (W : Directions n) (Y : Input n) (b : Table)
    (t : ℕ) : Bool :=
  let j := fromNumber n t
  onIdx fun i => decide
    (|evalChange e r W Y j i - 4 * 10^51 * b (number i) (number j)| ≤ 10^55)

theorem checkSamples_of_segments {e : Edges n} {r : Rows n} {W : Directions n}
    {Y : Input n} {b : Table} (hr : checkRows e r = true)
    (h : Segment (sampleColumn e r W Y b) 0 (3*n+3)) :
    checkSamples (eval e W) Y b = true := by
  apply checkSamples_of_quick hr
  apply onIdx_complete
  intro j
  have ht := h (number j) (Nat.zero_le _) (index j).isLt
  simp only [sampleColumn, fromNumber_number] at ht
  exact ht

end Erdos1045.Stationary.Grid
