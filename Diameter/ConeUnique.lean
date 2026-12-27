module

public import Diameter.WordContacts
public import Diameter.WordGlobal
import Diameter.BuildAfterWordReady

@[expose] public section

namespace Erdos1045.Cone

open Word
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {x : Fin (2*m) → ℂ}
  {f : Fin (2*m) → Fin (2*m)}

/-- Selecting a forward crossing forces the next crossing to be forward too.
After half a turn this contradicts antiperiodicity. -/
private theorem no_forward (ha : Anti s) (hi : Function.Injective f)
    (hf : ∀ i, Adj s i (f i)) (i : Fin (2*m)) :
    ¬ (s i = false ∧ f i = i + half m + 1) := by
  intro hi₀
  let P := fun j : Fin (2*m) => s j = false ∧ f j = j + half m + 1
  have step (j : Fin (2*m)) (hj : P j) : P (j+1) := by
    rcases hf (j+1) with he | he | ⟨he,_⟩
    · have he' : j+1 = j := hi (by rw [he, hj.2, add_right_comm])
      have hzero : (1 : Fin (2*m)) = 0 := add_left_cancel (he'.trans (add_zero j).symm)
      have hm := NeZero.pos m
      have hone := Fin.val_cast_of_lt (by omega : 1 < 2*m)
      rw [Nat.cast_one, hzero, Fin.val_zero] at hone
      omega
    · exact he
    · rw [add_sub_cancel_right, hj.1] at he
      contradiction
  have h (k : ℕ) : P (i + (k : Fin (2*m))) := by
    induction k with
    | zero => simpa using (show P i from hi₀)
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact step _ ih
  have he : (m : Fin (2*m)) = half m :=
    Fin.ext (Fin.val_cast_of_lt (by have := NeZero.pos m; omega))
  have hv := (h m).1
  simp [he, ha i, hi₀.1] at hv

/-- The opposite map is the only injective choice of diameter partners.
No symmetry assumption on the proposed assignment is needed. -/
theorem assignment_eq_half (ha : Anti s) (hc : Contacts s x)
    (hi : Function.Injective f) (hf : ∀ i, ‖x i - x (f i)‖ = 2) :
    ∀ i, f i = i + half m := by
  have hadj (i) := (hc i (f i)).mp (hf i)
  intro i
  rcases hadj i with h | h | ⟨h₁,h₂⟩
  · exact h
  · exact (no_forward ha hi hadj i h).elim
  let g : Fin (2*m) → Fin (2*m) := fun j => -f (-j)
  have hg : Function.Injective g := fun _ _ e => neg_injective (hi (neg_injective e))
  have hgm (j) : Adj (Word.mirror s) j (g j) := by
    rw [Adj.mirror, show -g j = f (-j) by simp [g]]
    exact hadj (-j)
  apply False.elim
  apply no_forward ha.mirror hg hgm (-i)
  constructor
  · simp [Word.mirror, h₁]
  · simp only [g, neg_neg, h₂, sub_eq_add_neg, neg_add, neg_half]

/-- Diameter matchings expressed without any chosen boundary labeling. -/
def Perfect {n : ℕ} (z : Fin n → ℂ) (u : Fin n → Fin n) : Prop :=
  Function.Involutive u ∧ ∀ i, ‖z i - z (u i)‖ = 2

theorem perfect_of_contacts {z : Fin (2*m) → ℂ} (σ : Equiv.Perm (Fin (2*m)))
    (ha : Anti s) (hc : Contacts s (z ∘ σ)) :
    ∃ u, Perfect z u ∧ ∀ v, Function.Injective v → (∀ i, ‖z i - z (v i)‖ = 2) → v = u := by
  let u := fun i => σ (σ.symm i + half m)
  refine ⟨u, ⟨?_,?_⟩,?_⟩
  · intro i
    simp [u]
  · intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, u] using hc.opposite (σ.symm i)
  · intro v hi hv
    let f := fun i => σ.symm (v (σ i))
    have hfi : Function.Injective f := σ.symm.injective.comp (hi.comp σ.injective)
    have hfc (i) : ‖(z ∘ σ) i - (z ∘ σ) (f i)‖ = 2 := by simp [f, hv]
    funext i
    simpa only [f, Equiv.apply_symm_apply, u] using
      congrArg σ (assignment_eq_half ha hc hfi hfc (σ.symm i))

theorem contacts_of_no_long (hm : 2 ≤ m) (hnl : NoLong m) (ho : BoundaryOrder x) (hz : Optimal x) :
    ∃! s, Word.Anti s ∧ Word.Contacts s x := by
  obtain ⟨hg,ho',hd⟩ := Word.normalize_ccw hm ho
  have hz' := hd.optimal hz
  obtain ⟨s,⟨ha,hc⟩,_⟩ := (hz'.word_iff_no_long hm ho').mpr
    (hnl _ hz' ho' hg)
  have hs := hd.symm.contacts hc
  exact ⟨s, ⟨ha,hs⟩, fun _ h => Word.Contacts.unique hm h.2 hs⟩

theorem assignment_of_no_long (hm : 2 ≤ m) (hnl : NoLong m) (hz : Optimal x) :
    ∃ u, Perfect x u ∧ ∀ v, Function.Injective v → (∀ i, ‖x i - x (v i)‖ = 2) → v = u := by
  obtain ⟨σ,ho,hz'⟩ := hz.exists_boundaryOrder (by omega)
  obtain ⟨_,⟨ha,hc⟩,_⟩ := contacts_of_no_long hm hnl ho hz'
  exact perfect_of_contacts σ ha hc

end Erdos1045.Cone
