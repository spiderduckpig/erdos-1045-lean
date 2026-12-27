module

public import Diameter.GraphSlotValue
import Diameter.BuildGroup0350

/-!
# Finite checks for the ordering of the slots in a reference
-/

@[expose] public section

namespace Erdos1045.Sine

open Finset Thrackle Fin.NatCast

variable {n : ℕ} [NeZero n] {c : List ℕ} {σ : Equiv.Perm (Fin n)} {z : Fin n → ℂ}

/-- The successor rule and the core vertices of the contact graph, expressed
entirely in the labels of the blocks. -/
def SeedOrder (c : List ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ j : Fin c.length, ∀ k : Fin n,
    (c.take j.val).sum ≤ k.val → k.val < (c.take (j.val+1)).sum →
      σ k + 1 = σ (if k.val + 1 < (c.take (j.val+1)).sum then ((k.val+1:ℕ) : Fin n)
        else ((c.take ((j.val+2) % c.length)).sum : Fin n))) ∧
  (∀ k : Fin n, (∃ i l : Fin n, i ≠ l ∧ Contact c k.val i.val = true ∧
     Contact c k.val l.val = true) ↔ ∃ j : Fin c.length, (c.take j.val).sum = k.val)

instance : Decidable (SeedOrder c σ) := by
  unfold SeedOrder
  infer_instance

namespace SeedOrder

theorem next (h : SeedOrder c σ) (b : Blocks n) (hc : List.ofFn b.c = c)
    (j k : ℕ) (hj : j < b.h) (hl : b.J j ≤ k) (hu : k < b.J (j+1)) :
    σ (k : Fin n) + 1 = σ (if k+1 < b.J (j+1) then ((k+1 : ℕ) : Fin n)
      else (b.J ((j+2) % b.h) : Fin n)) := by
  have hh : j < c.length := by rw [b.word_length hc]; exact hj
  have hk := hu.trans_le (b.J_le_n hj)
  have hm := Nat.mod_lt (j+2) (show 0 < b.h by omega)
  rw [b.J_eq_take_of_word hc j hj.le] at hl
  rw [b.J_eq_take_of_word hc _ hj] at hu
  rw [b.J_eq_take_of_word hc _ hj,b.J_eq_take_of_word hc _ hm.le,← b.word_length hc]
  simpa only [Fin.val_cast_of_lt hk] using
    h.1 ⟨j,hh⟩ (k : Fin n) (by simpa only [Fin.val_cast_of_lt hk] using hl)
      (by simpa only [Fin.val_cast_of_lt hk] using hu)

theorem is_core (h : SeedOrder c σ) (b : Blocks n) (hc : List.ofFn b.c = c)
    (he : ∀ i j : Fin n, ‖z (σ i) - z (σ j)‖ = 2 ↔ Contact c i.val j.val = true)
    (k : ℕ) (hk : k < n) :
    σ (k : Fin n) ∈ core (diameterGraph z) ↔ ∃ j, j < b.h ∧ b.J j = k := by
  have hl (i : Fin n) : σ i ∈ partners (diameterGraph z) univ (σ (k : Fin n)) ↔
      Contact c (k : Fin n).val i.val = true := by
    rw [mem_partners,diameterGraph_adj,he]
    simp
  rw [mem_core,one_lt_card]
  refine Iff.trans ?_ ((h.2 (k : Fin n)).trans ?_)
  · constructor
    · rintro ⟨a,ha,l,hl',hne⟩
      obtain ⟨x,rfl⟩ := σ.surjective a
      obtain ⟨y,rfl⟩ := σ.surjective l
      exact ⟨x,y,fun e => hne (congrArg σ e),(hl x).mp ha,(hl y).mp hl'⟩
    rintro ⟨x,y,hne,hx,hy⟩
    exact ⟨_,(hl x).mpr hx,_,(hl y).mpr hy,σ.injective.ne hne⟩
  rw [Fin.val_cast_of_lt hk]
  constructor
  · rintro ⟨j,hj⟩
    have ht : j.val < b.h := (b.word_length hc) ▸ j.isLt
    exact ⟨j.val,ht,(b.J_eq_take_of_word hc j.val ht.le).trans hj⟩
  rintro ⟨j,hj,he⟩
  exact ⟨⟨j,by rw [b.word_length hc]; exact hj⟩,(b.J_eq_take_of_word hc j hj.le).symm.trans he⟩

end SeedOrder

end Erdos1045.Sine
