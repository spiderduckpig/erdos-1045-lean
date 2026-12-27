module

public import Diameter.GraphWalk
public import Diameter.Word
public import Mathlib.Data.Finset.Sort
import Diameter.BuildGroup0028

/-!
# Sorting a half-turn of contacts

The sum of the ordinary (unreduced) endpoint indices orders increasing
pairs. Both endpoints then move monotonically. The other half-turn is
the same list with endpoints exchanged.
-/

@[expose] public section

namespace Erdos1045

open Finset

variable {n m : ℕ} {G : SimpleGraph (Fin n)}

/-- A list of all increasing edges in order of their endpoint sums. -/
structure ContactHalf (G : SimpleGraph (Fin n)) (m : ℕ) where
  pair : Fin m → Fin n × Fin n
  mem : ∀ i, pair i ∈ edgesUp G
  onto : ∀ p ∈ edgesUp G, ∃ i, pair i = p
  increasing : StrictMono fun i => (pair i).1.val + (pair i).2.val

theorem Thrackle.contactHalf (ht : Thrackle G) (hm : (edgesUp G).card = m) :
    Nonempty (ContactHalf G m) := by
  classical
  let f := fun p : Fin n × Fin n => p.1.val + p.2.val
  have hinj : Set.InjOn f (edgesUp G : Set (Fin n × Fin n)) := by
    intro p hp q hq he
    apply ht.sum_injOn hp hq
    apply Fin.ext
    change (p.1 + p.2).val = (q.1 + q.2).val
    rw [Fin.val_add,Fin.val_add]
    exact congrArg (· % n) he
  let S := (edgesUp G).image f
  have hs : S.card = m := (card_image_of_injOn hinj).trans hm
  let e := S.orderEmbOfFin hs
  have hex : ∀ i : Fin m, ∃ p ∈ edgesUp G, f p = e i :=
    fun i => mem_image.mp (S.orderEmbOfFin_mem hs i)
  choose p hp he using hex
  refine ⟨⟨p,hp,?_,?_⟩⟩
  · intro q hq
    have hr : f q ∈ Set.range e := by
      rw [show Set.range e = ↑S from S.range_orderEmbOfFin hs]
      exact mem_image_of_mem f hq
    obtain ⟨i,hi⟩ := hr
    exact ⟨i,hinj (hp i) hq ((he i).trans hi)⟩
  · intro i j hij
    change f (p i) < f (p j)
    rw [he,he]
    exact e.strictMono hij

namespace ContactHalf

variable (Q : ContactHalf G m)

theorem lt (i : Fin m) : (Q.pair i).1 < (Q.pair i).2 := (mem_edgesUp.mp (Q.mem i)).1

theorem adj (i : Fin m) : G.Adj (Q.pair i).1 (Q.pair i).2 := (mem_edgesUp.mp (Q.mem i)).2

theorem injective : Function.Injective Q.pair := by
  intro i j he
  apply Q.increasing.injective
  exact congrArg (fun p : Fin n × Fin n => p.1.val + p.2.val) he

theorem interleave (ht : Thrackle G) (i j : Fin m) (hij : i ≤ j) :
    (Q.pair i).1 ≤ (Q.pair j).1 ∧ (Q.pair j).1 ≤ (Q.pair i).2 ∧
    (Q.pair i).2 ≤ (Q.pair j).2 := by
  have h := ht.interleave (Q.lt i) (Q.lt j) (Q.adj i) (Q.adj j)
  have h' : (Q.pair i).1.val + (Q.pair i).2.val ≤
      (Q.pair j).1.val + (Q.pair j).2.val := Q.increasing.monotone hij
  omega

def low (i : Fin m) : Fin (2*m) := ⟨i.val,by omega⟩
def high (i : Fin m) : Fin (2*m) := ⟨m+i.val,by omega⟩

@[simp] theorem val_low (i : Fin m) : (low i).val = i.val := rfl
@[simp] theorem val_high (i : Fin m) : (high i).val = m+i.val := rfl

theorem halves (r : Fin (2*m)) : (∃ i, r = low i) ∨ ∃ i, r = high i := by
  by_cases h : r.val < m
  · exact Or.inl ⟨⟨r.val,h⟩,rfl⟩
  · refine Or.inr ⟨⟨r.val-m,by omega⟩,Fin.ext ?_⟩
    rw [val_high]
    dsimp
    omega

def directed (r : Fin (2*m)) : Fin n × Fin n :=
  if h : r.val < m then Q.pair ⟨r.val,h⟩ else (Q.pair ⟨r.val-m,by omega⟩).swap

@[simp] theorem directed_low (i : Fin m) : Q.directed (low i) = Q.pair i := by
  simp [directed,i.isLt]

@[simp] theorem directed_high (i : Fin m) : Q.directed (high i) = (Q.pair i).swap := by
  simp [directed]

theorem directed_adj (r : Fin (2*m)) : G.Adj (Q.directed r).1 (Q.directed r).2 := by
  rcases halves r with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [directed_low]; exact Q.adj i
  · rw [directed_high]; exact (Q.adj i).symm

theorem directed_first (r : Fin (2*m)) (hr : r.val < m) :
    (Q.directed r).1 < (Q.directed r).2 := by
  rw [directed, dite_eq_left hr]
  exact Q.lt _

theorem directed_onto {a b : Fin n} (e : G.Adj a b) :
    ∃ r, Q.directed r = (a,b) := by
  rcases lt_or_gt_of_ne e.ne with h | h
  · obtain ⟨i,hi⟩ := Q.onto (a,b) (mem_edgesUp.mpr ⟨h,e⟩)
    exact ⟨low i,by rw [directed_low,hi]⟩
  · obtain ⟨i,hi⟩ := Q.onto (b,a) (mem_edgesUp.mpr ⟨h,e.symm⟩)
    exact ⟨high i,by rw [directed_high,hi]; rfl⟩

theorem directed_inj : Function.Injective Q.directed := by
  intro r s h
  have hn : ∀ i j, Q.pair i ≠ (Q.pair j).swap := by
    intro i j he
    have hi := Q.lt i
    rw [he] at hi
    exact hi.not_ge (Q.lt j).le
  rcases halves r with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases halves s with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [directed_low,directed_low] at h
    exact congrArg low (Q.injective h)
  · rw [directed_low,directed_high] at h
    exact (hn i j h).elim
  · rw [directed_high,directed_low] at h
    exact (hn j i h.symm).elim
  · rw [directed_high,directed_high] at h
    exact congrArg high (Q.injective (by simpa using congrArg Prod.swap h))

theorem source_mono (ht : Thrackle G) : Monotone (fun r => (Q.directed r).1) := by
  intro r s hrs
  rcases halves r with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases halves s with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [Fin.le_def,val_low,val_high] at hrs <;>
    simp only [directed_high,directed_low,Prod.fst_swap]
  · exact (Q.interleave ht i j hrs).1
  · rcases le_total i j with h | h
    · exact (Q.interleave ht i j h).1.trans (Q.lt j).le
    · exact (Q.interleave ht j i h).2.1
  · omega
  · exact (Q.interleave ht i j (by omega)).2.2

variable [NeZero m]

@[simp] theorem low_add_half (i : Fin m) : low i + Word.half m = high i := by
  apply Fin.ext
  simp [Word.val_add_half,i.isLt,add_comm]

@[simp] theorem high_add_half (i : Fin m) : high i + Word.half m = low i := by
  rw [← low_add_half,Word.add_half_twice]

theorem directed_half (r : Fin (2*m)) :
    Q.directed (r + Word.half m) = (Q.directed r).swap := by
  rcases halves r with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> simp

end ContactHalf
end Erdos1045
