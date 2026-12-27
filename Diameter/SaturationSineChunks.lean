module

public import Diameter.SaturationSinePhase
public import Diameter.SaturationSineParts

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart.Path

open Finset Real

variable {n m : ℕ} [NeZero n] {z : Fin n → ℂ} {d : Chart z} (p : d.Path m)
variable {a b i j : ℕ} {A : Finset ℕ} {r : ℕ × ℕ}

/-- Half the angle occupied by an uninterrupted piece of the selected arc. -/
def X (r : ℕ × ℕ) : ℝ := d.S (p.U r.1 r.2)

def finish (A : Finset ℕ) (r : ℕ × ℕ) : ℝ := p.phase A r.1 + 2 * p.X r

def chunk (A : Finset ℕ) (r : ℕ × ℕ) : ℂ := segment (p.phase A r.1) (p.finish A r)

def flat (A : Finset ℕ) (a k : ℕ) : ℝ :=
  p.phase A a + (p.phase ∅ k - p.phase ∅ a)

theorem flat_inside (hr : r ∈ parts A a b) (hb : b ≤ m) (hi : i ∈ Ico r.1 r.2) :
    p.flat A r.1 i = p.phase A i := by
  obtain ⟨_,_,he,_,_,hn⟩ := mem_parts.mp hr
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have h₁ := p.phase_diff A hl ((hu.le.trans he).trans hb)
  have h₂ := p.phase_diff ∅ hl ((hu.le.trans he).trans hb)
  have hz : (A.filter fun k => r.1 < k ∧ k ≤ i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hk,hlk,hki⟩ := mem_filter.mp hk
    exact hn _ hk ⟨hlk,hki.trans_lt hu⟩
  rw [hz,sum_empty] at h₁
  simp only [filter_empty,sum_empty] at h₂
  rw [flat]
  linarith

theorem flat_step (hr : r ∈ parts A a b) (hb : b ≤ m) (hi : i ∈ Ico r.1 r.2) :
    p.flat A r.1 (i+1) = p.phase A i + d.q (p.l i) := by
  have hi' := (mem_Ico.mp hi).2.trans_le ((mem_parts.mp hr).2.2.1.trans hb)
  rw [← p.flat_inside hr hb hi,flat,flat,p.phase_step ∅ hi']
  simp
  ring

theorem flat_end (hr : r ∈ parts A a b) (hb : b ≤ m) :
    p.flat A r.1 r.2 = p.finish A r := by
  obtain ⟨_,h,h',_⟩ := mem_parts.mp hr
  rw [flat,p.phase_diff ∅ h.le (h'.trans hb),finish,X]
  simp

theorem finish_le (hA : A ⊆ p.missing) (hr : r ∈ parts A a b) (hb : b ≤ m) :
    p.finish A r ≤ π := by
  obtain ⟨_,h,h',_⟩ := mem_parts.mp hr
  have ht := p.flat_step hr hb (i := r.2-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [Nat.sub_add_cancel (by omega),p.flat_end hr hb] at ht
  rw [ht]
  exact p.phase_le hA (by omega)

theorem chunk_eq (hr : r ∈ parts A a b) (hb : b ≤ m) :
    (∑ i ∈ Ico r.1 r.2, p.piece A i) = p.chunk A r := by
  have he (i) (hi : i ∈ Ico r.1 r.2) :
      p.piece A i = ray (p.flat A r.1 (i+1)) - ray (p.flat A r.1 i) := by
    rw [p.flat_step hr hb hi,p.flat_inside hr hb hi,piece,segment]
  rw [sum_congr rfl he,sum_Ico_sub (fun i => ray (p.flat A r.1 i)) (mem_parts.mp hr).2.1.le,
    p.flat_end hr hb,chunk,segment,flat,sub_self,add_zero]

theorem chunk_sum (A : Finset ℕ) (a : ℕ) (hb : b ≤ m) :
    (∑ i ∈ Ico a b, p.piece A i) = ∑ r ∈ parts A a b, p.chunk A r := by
  rw [sum_parts _ A]
  exact sum_congr rfl fun _ hr => p.chunk_eq hr hb

theorem piece_insert (hj : j ∉ A) (i : ℕ) :
    p.piece (insert j A) i =
      if j ≤ i then p.piece A i * ray (2 * d.S (p.gap j)) else p.piece A i := by
  rw [piece,p.phase_insert _ hj,piece]
  split
  · rw [segment,segment,add_right_comm (p.phase A i),ray_add _ (2 * d.S (p.gap j)),
      ray_add (p.phase A i) (2 * d.S (p.gap j)),sub_mul]
  · rw [add_zero]

theorem split_resultant (A : Finset ℕ) (hj : j ≤ m) :
    p.resultant A = (∑ r ∈ parts A 0 j, p.chunk A r) +
      ∑ s ∈ parts A j m, p.chunk A s := by
  rw [resultant,← sum_range_add_sum_Ico _ hj,← p.chunk_sum _ 0 hj,
    ← p.chunk_sum _ j le_rfl,Nat.Ico_zero_eq_range]

theorem insert_resultant (hj : j ≤ m) (hnew : j ∉ A) :
    p.resultant (insert j A) = (∑ r ∈ parts A 0 j, p.chunk A r) +
      (∑ s ∈ parts A j m, p.chunk A s) * ray (2 * d.S (p.gap j)) := by
  rw [resultant,← sum_range_add_sum_Ico _ hj,← p.chunk_sum _ 0 hj,
    ← p.chunk_sum _ j le_rfl,Nat.Ico_zero_eq_range,sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by
      rw [p.piece_insert hnew,ite_eq_right (not_le.mpr (mem_range.mp hi))]
  · exact sum_congr rfl fun i hi => by
      rw [p.piece_insert hnew,ite_eq_left (mem_Ico.mp hi).1]

end Erdos1045.Sine.Chart.Path
