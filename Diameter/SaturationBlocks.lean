module

public import Diameter.GraphBlocks
public import Diameter.GraphHub
public import Diameter.ConvexTurn
import Diameter.BuildGroup0068

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle
open scoped Real
open Fin.NatCast

variable {n : ℕ}

/-- Endpoints of the successive blocks in a half turn of the diameter graph. -/
structure Blocks (n : ℕ) where
  h : ℕ
  h_min : 3 ≤ h
  h_odd : Odd h
  J : ℕ → ℕ
  J_zero : J 0 = 0
  J_end : J h = n
  J_step : ∀ j, j < h → J j < J (j+1)

namespace Blocks

variable (b : Blocks n)

theorem J_lt {j k : ℕ} (hjk : j < k) (hk : k ≤ b.h) : b.J j < b.J k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases (Nat.le_of_lt_succ hjk).eq_or_lt with h|h
    · exact h ▸ b.J_step k hk
    · exact (ih h (by omega)).trans (b.J_step k hk)

theorem J_le {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ b.h) : b.J j ≤ b.J k :=
  hjk.eq_or_lt.elim (fun h => by rw [h]) (fun h => (b.J_lt h hk).le)

theorem J_lt_n {j : ℕ} (hj : j < b.h) : b.J j < n := by
  simpa only [b.J_end] using b.J_lt hj le_rfl

theorem J_le_n {j : ℕ} (hj : j ≤ b.h) : b.J j ≤ n := by
  simpa only [b.J_end] using b.J_le hj le_rfl

/-- Number of advances, including the initial cycle site, in one block. -/
def c (j : Fin b.h) : ℕ := b.J (j.val+1) - b.J j.val

theorem c_pos (j : Fin b.h) : 0 < b.c j := Nat.sub_pos_of_lt (b.J_step _ j.isLt)

theorem J_eq_sum (j : ℕ) (hj : j ≤ b.h) :
    b.J j = ∑ r ∈ range j, (b.J (r+1) - b.J r) := by
  induction j with
  | zero => simp [b.J_zero]
  | succ j ih =>
    rw [sum_range_succ, ← ih (by omega)]
    exact (Nat.add_sub_of_le (b.J_step _ hj).le).symm

theorem sum_c : (∑ j, b.c j) = n := by
  have he := b.J_eq_sum b.h le_rfl
  rw [b.J_end, ← Fin.sum_univ_eq_sum_range] at he
  exact he.symm

theorem locate (k : ℕ) (hk : k < n) :
    ∃! j, j < b.h ∧ b.J j ≤ k ∧ k < b.J (j+1) := by
  let s := (range b.h).filter fun j => b.J j ≤ k
  have hs : s.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by have := b.h_min; omega), by rw [b.J_zero]; omega⟩⟩
  let j := s.max' hs
  obtain ⟨hj,hj'⟩ := mem_filter.mp (s.max'_mem hs)
  have hjh : j < b.h := mem_range.mp hj
  have hjk : k < b.J (j+1) := by
    rcases (Nat.succ_le_of_lt hjh).eq_or_lt with he | he
    · rwa [show j+1 = b.h from he,b.J_end]
    · by_contra! h
      exact Nat.not_succ_le_self j (s.le_max' _ (mem_filter.mpr ⟨mem_range.mpr he,h⟩))
  refine ⟨j,⟨hjh,hj',hjk⟩,?_⟩
  rintro i ⟨hi,h₁,h₂⟩
  have hle : i ≤ j := s.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hi,h₁⟩)
  exact hle.eq_or_lt.elim id fun h => (h₂.not_ge ((b.J_le h hjh.le).trans hj')).elim

end Blocks

variable [NeZero n] {G : SimpleGraph (Fin n)}

/-- A partition cut at precisely the contacts with two nonleaf endpoints.
The first block holds the source fixed. -/
structure Runs (o : ContactOrder G n) extends Blocks n where
  h_core : h = (core G).card
  first : o.source 0 = o.source (0+1)
  starts : ∀ k : ℕ, k < n →
    ((k : Fin (2*n)) ∈ o.boundaries ↔ ∃ j, j < h ∧ J j = k)

theorem slot_val {k : ℕ} (hk : k ≤ n) : (k : Fin (2*n)).val = k := by
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (by have := NeZero.ne n; omega)]

theorem half_cast : (n : Fin (2*n)) = Word.half n := Fin.ext (slot_val le_rfl)

/-- Rooting at a core site places the first contact at a block change. -/
theorem first_change (o : ContactOrder G n) (h₀ : (0 : Fin n) ∈ core G) :
    (0 : Fin (2*n)) ∈ o.boundaries ∧ o.source 0 = o.source (0+1) := by
  have hn := NeZero.ne n
  have hs : o.source 0 = 0 := by simpa only [o.start_zero] using o.source_start 0
  have hv : (1 : Fin (2*n)).val = 1 :=
    (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  have hh : (0 : Fin (2*n)) + Word.half n ≤ 0-1 := by
    rw [zero_add]
    have he := Fin.coe_int_sub_eq_ite (0 : Fin (2*n)) 1
    have := Word.val_half n
    have h0 : (0 : Fin (2*n)).val = 0 := rfl
    split at he <;> omega
  have hne : o.source (0-1) ≠ o.source 0 :=
    ((o.first 0 (by rw [Fin.val_zero]; omega)).trans_le (by
      have h := o.source_mono hh
      rwa [o.source_half] at h)).ne'
  have ht := (o.exclusive 0).mp hne
  have he := ((o.source_mem_core_iff 0).mp (hs.symm ▸ h₀)).resolve_left hne
  exact ⟨mem_filter.mpr ⟨mem_univ _,(o.block_boundary 0).mpr (.inr ⟨ht,he⟩)⟩,he⟩

theorem exists_runs (o : ContactOrder G n) (ht : Thrackle G)
    (hf : (edgesUp G).card = n) (h₀ : (0 : Fin n) ∈ core G) : Nonempty (Runs o) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨hzero,hfirst⟩ := first_change o h₀
  let s := o.boundaries.filter fun r => r.val < n
  let h := (core G).card
  have hcard : s.card = h := o.half_boundaries_card ht hf
  let e := s.orderEmbOfFin hcard
  have he (j : Fin h) : e j ∈ s := s.orderEmbOfFin_mem hcard j
  have hs (j : Fin h) : (e j).val < n := (mem_filter.mp (he j)).2
  have honto (r : Fin (2*n)) (hr : r ∈ s) : ∃ j, e j = r := by
    change r ∈ Set.range e
    rw [show Set.range e = ↑s from s.range_orderEmbOfFin hcard]
    exact hr
  let J := fun j : ℕ => if hj : j < h then (e ⟨j,hj⟩).val else n
  have hmin : 3 ≤ h := by
    obtain ⟨k,hk,heq,_⟩ := ht.ordered_core hf hn
    unfold h
    omega
  have hJ0 : J 0 = 0 := by
    obtain ⟨j,hj⟩ := honto 0 (mem_filter.mpr ⟨hzero,hn⟩)
    have hm := e.monotone (show (⟨0,by omega⟩ : Fin h) ≤ j from Nat.zero_le _)
    rw [hj] at hm
    rw [show J 0 = (e ⟨0,by omega⟩).val by simp [J,show 0 < h by omega]]
    exact Nat.eq_zero_of_le_zero hm
  have hJ (j : ℕ) (hj : j < h) : J j < J (j+1) := by
    simp only [J,dite_eq_left hj]
    split
    · exact e.strictMono (show (⟨j,hj⟩ : Fin h) < ⟨j+1,by omega⟩ from Nat.lt_succ_self _)
    · exact hs _
  refine ⟨{ h := h
            h_min := hmin
            h_odd := ht.odd_core hf hn
            J := J
            J_zero := hJ0
            J_end := by simp [J]
            J_step := hJ
            h_core := rfl
            first := hfirst
            starts := ?_ }⟩
  intro k hk
  constructor
  · intro hr
    obtain ⟨j,hj⟩ := honto k (mem_filter.mpr ⟨hr,by rwa [slot_val hk.le]⟩)
    exact ⟨j.val,j.isLt,by simp only [J,dite_eq_left j.isLt,Fin.eta,hj,slot_val hk.le]⟩
  · rintro ⟨j,hj,rfl⟩
    have hv : (J j : Fin (2*n)) = e ⟨j,hj⟩ := by
      apply Fin.ext
      rw [slot_val hk.le]
      simp only [J,dite_eq_left hj]
    rw [hv]
    exact (mem_filter.mp (he _)).1

end Erdos1045.Sine
