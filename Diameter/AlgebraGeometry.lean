module

public import Diameter.WordGlobal
public import Diameter.WordExact
import Diameter.BuildGroup0194

/-!
# Geometric consequences of a canonical optimizer

Conjugating permutations transfers the full symmetry count to any
labeling. Reflection of the canonical representative absorbs every
orientation reversal into the labels, so a translation and a direct
rotation suffice for the geometric orbit.
-/

@[expose] public section

namespace Erdos1045.Word

open scoped ComplexConjugate

section Relabel

variable {n : ℕ} {x z : Fin n → ℂ}

/-- Change from labels of x to labels of x ∘ e. -/
def changeLabels (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun p := (e.trans p).trans e.symm
  invFun p := (e.symm.trans p).trans e
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

theorem SameDistances.changeLabels_iff {e : Equiv.Perm (Fin n)}
    (h : SameDistances (x ∘ e) z) (p : Equiv.Perm (Fin n)) :
    SameDistances x (x ∘ p) ↔ SameDistances z (z ∘ changeLabels e p) := by
  constructor
  · intro hp i j
    rw [Function.comp_apply, Function.comp_apply, h (changeLabels e p i) (changeLabels e p j),
      h i j]
    simpa [changeLabels] using hp (e i) (e j)
  · intro hp i j
    have hh := hp (e.symm i) (e.symm j)
    rw [Function.comp_apply, Function.comp_apply, h (changeLabels e p (e.symm i))
      (changeLabels e p (e.symm j)), h (e.symm i) (e.symm j)] at hh
    simpa [changeLabels] using hh

theorem SameDistances.symmetries_card {e : Equiv.Perm (Fin n)}
    (h : SameDistances (x ∘ e) z) :
    Nat.card {p : Equiv.Perm (Fin n) // SameDistances x (x ∘ p)} =
      Nat.card {p : Equiv.Perm (Fin n) // SameDistances z (z ∘ p)} :=
  Nat.card_congr ((changeLabels e).subtypeEquiv h.changeLabels_iff)

theorem leaves_reindex (x : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    (leaves (x ∘ e)).card = (leaves x).card := by
  have h (i : Fin n) : i ∈ leaves (x ∘ e) ↔ e i ∈ leaves x := by
    rw [mem_leaves, mem_leaves]
    constructor
    · rintro ⟨j, hj, hu⟩
      refine ⟨e j, hj, fun k hk => ?_⟩
      obtain ⟨k, rfl⟩ := e.surjective k
      exact congrArg e (hu k hk)
    · rintro ⟨j, hj, hu⟩
      obtain ⟨j, rfl⟩ := e.surjective j
      exact ⟨j, hj, fun k hk => e.injective (hu (e k) hk)⟩
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (e.subtypeEquiv h))

end Relabel

variable {m : ℕ} [NeZero m] {x y z : Fin (2*m) → ℂ}

theorem Description.symmetries_of_optimal (d : Description z) (hm : 3 ≤ m)
    (hx : Optimal x) :
    Nat.card {p : Equiv.Perm (Fin (2*m)) // SameDistances x (x ∘ p)} =
      if 3 ∣ m then 6 else 2 := by
  obtain ⟨e, he⟩ := (d.unique x).mp hx
  exact he.sameDistances.symmetries_card.trans (d.symmetry_count hm)

/-- In arbitrary labels the symmetries are the conjugates of exactly
the allowable turns and reversals in the canonical labeling. -/
theorem Description.isometries_of_optimal (d : Description z) (hm : 3 ≤ m)
    (hx : Optimal x) :
    ∃ e : Equiv.Perm (Fin (2*m)), Motion (x ∘ e) z ∧
      ∀ p : Equiv.Perm (Fin (2*m)), SameDistances x (x ∘ p) ↔
        let q := changeLabels e p
        q 0 ∈ allowedTurns m ∧ ((∀ i, q i = i + q 0) ∨ (∀ i, q i = -i + q 0)) := by
  obtain ⟨e, he⟩ := (d.unique x).mp hx
  exact ⟨e, he, fun p => (he.sameDistances.changeLabels_iff p).trans (d.isometry_iff hm _)⟩

/-- In the canonical chart a third turn exists precisely at multiples of six. -/
theorem Description.thirdTurn_iff (d : Description z) (hm : 3 ≤ m) :
    ThirdTurn z ↔ 3 ∣ m := by
  refine ⟨?_, d.rotation⟩
  rintro ⟨c, u, hu, _, _, h⟩
  have hs : SameDistances z (z ∘ Equiv.addRight (third m)) := by
    intro i j
    change ‖z (i + third m) - z (j + third m)‖ = _
    rw [h, h, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, hu,
      one_mul]
  have ht := ((d.isometry_iff hm _).mp hs).1
  change 0 + third m ∈ allowedTurns m at ht
  rw [zero_add, mem_allowedTurns] at ht
  rcases ht with ht | ht
  · have he := congrArg Fin.val ht
    rw [val_third, Fin.val_zero] at he
    omega
  · exact ht.1

/-- The unlabeled orbit can be parametrized without a reflection parameter. -/
theorem Description.direct_iff (d : Description z) (x : Fin (2*m) → ℂ) :
    Optimal x ↔ ∃ (e : Equiv.Perm (Fin (2*m))) (a u : ℂ),
      ‖u‖ = 1 ∧ ∀ i, x (e i) = a + u*z i := by
  constructor
  · intro hx
    obtain ⟨e, he⟩ := (d.unique x).mp hx
    obtain ⟨a, u, hu, hd | hd⟩ := he.sameDistances.symm.motion
      (d.optimal.injective.ne (half_ne_zero m))
    · exact ⟨e, a, u, hu, hd⟩
    · refine ⟨(Equiv.neg _).trans e, a, u, hu, fun i => ?_⟩
      change (x ∘ e) (-i) = _
      rw [hd, d.reversal, starRingEnd_self_apply]
  · rintro ⟨e, a, u, hu, hd⟩
    have he : Motion z (x ∘ e) := ⟨a, u, hu, .inl hd⟩
    have hx := he.sameDistances.optimal d.optimal
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using hx.comp_perm e.symm

theorem Description.congruent (d : Description z) (hx : Optimal x) (hy : Optimal y) :
    ∃ e : Equiv.Perm (Fin (2*m)), Motion (x ∘ e) y := by
  obtain ⟨p, hp⟩ := (d.unique x).mp hx
  obtain ⟨q, hq⟩ := (d.unique y).mp hy
  have hd : SameDistances (x ∘ (q.symm.trans p)) y := by
    simpa only [Function.comp_def, Equiv.trans_apply, Equiv.apply_symm_apply] using
      (hp.sameDistances.trans hq.sameDistances.symm).reindex q.symm
  exact ⟨_, hd.motion ((hx.comp_perm _).injective.ne (half_ne_zero m))⟩

end Erdos1045.Word
