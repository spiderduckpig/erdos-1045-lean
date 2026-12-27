module

public import Diameter.AlgebraGeometry

/-!
# Uniqueness of the opposite pairing

An injective selection of one contact at every vertex cannot contain
a forward crossing. Such a crossing forces the next slot to be another
forward crossing, contrary to antiperiodicity. Reversing the permutation
also rules out backward crossings.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {x : Fin (2*m) → ℂ}

open scoped Fin.NatCast in
private theorem Anti.no_forward (ha : Anti s) (p : Equiv.Perm (Fin (2*m)))
    (hp : ∀ i, Adj s i (p i)) (i : Fin (2*m)) :
    ¬ (s i = false ∧ p i = i + half m + 1) := by
  have hm := NeZero.pos m
  have h₁ : (1 : Fin (2*m)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
    contradiction
  let F (j : Fin (2*m)) := s j = false ∧ p j = j + half m + 1
  have step (j : Fin (2*m)) (hj : F j) : F (j+1) := by
    rcases hp (j+1) with h | h | ⟨h, _⟩
    · have he : p (j+1) = p j := by rw [h, hj.2, add_right_comm]
      exact (h₁ (add_eq_left.mp (p.injective he))).elim
    · exact h
    · rw [add_sub_cancel_right, hj.1] at h
      contradiction
  intro hi
  have all (k : ℕ) : F (i + (k : Fin (2*m))) := by
    induction k with
    | zero => simpa using (show F i from hi)
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact step _ ih
  have hh : (m : Fin (2*m)) = half m := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), val_half]
  have he := (all m).1
  rw [hh, ha, hi.1] at he
  contradiction

/-- Even without assuming involutivity, the unique permutation supported
on contacts of an antiperiodic word is the opposite pairing. -/
theorem Contacts.matching_eq (hc : Contacts s x) (ha : Anti s)
    (p : Equiv.Perm (Fin (2*m))) (hp : ∀ i, ‖x i - x (p i)‖ = 2) :
    p = Equiv.addRight (half m) := by
  have h (i) := (hc i _).mp (hp i)
  have hr (i) : Adj s i (p.symm i) := by
    simpa only [Equiv.apply_symm_apply] using (h (p.symm i)).symm ha
  apply Equiv.ext
  intro i
  rcases h i with hi | hi | ⟨hi, he⟩
  · exact hi
  · exact (ha.no_forward p h i hi).elim
  · exfalso
    apply ha.no_forward p.symm hr (p i)
    constructor
    · rw [he, show i + half m - 1 = i - 1 + half m by abel, ha, hi]
      rfl
    · rw [Equiv.symm_apply_apply, he,
        show i + half m - 1 + half m + 1 = i + half m + half m by abel,
        add_half_twice]

/-- The unoriented statement in arbitrary vertex labels. -/
theorem Contacts.unique_pairing {e : Equiv.Perm (Fin (2*m))}
    (hc : Contacts s (x ∘ e)) (ha : Anti s) :
    ∃ p : Equiv.Perm (Fin (2*m)), Function.Involutive p ∧
      (∀ i, ‖x i - x (p i)‖ = 2) ∧
      ∀ q : Equiv.Perm (Fin (2*m)), (∀ i, ‖x i - x (q i)‖ = 2) → q = p := by
  refine ⟨(changeLabels e).symm (Equiv.addRight (half m)), ?_, ?_, ?_⟩
  · intro i
    change e (e.symm (e (e.symm i + half m)) + half m) = i
    rw [e.symm_apply_apply, add_half_twice, e.apply_symm_apply]
  · intro i
    change ‖x i - x (e (e.symm i + half m))‖ = 2
    simpa only [Function.comp_apply, e.apply_symm_apply] using hc.opposite (e.symm i)
  · intro q hq
    apply (changeLabels e).injective
    rw [Equiv.apply_symm_apply]
    apply hc.matching_eq ha
    intro i
    simpa only [Function.comp_apply, changeLabels, Equiv.coe_fn_mk, Equiv.trans_apply,
      e.apply_symm_apply] using hq (e i)

end Erdos1045.Word
