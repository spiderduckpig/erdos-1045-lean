module

public import Diameter.WordTarget
public import Diameter.WordPeriods
public import Diameter.WordOrder
public import Mathlib.SetTheory.Cardinal.Finite
import Diameter.BuildGroup0067

/-!
# Full symmetry group of the balanced optimizer

On a canonical counterclockwise list, a distance-preserving permutation
is one of at most two or six possible label permutations. The symmetries
in the optimizer description realize all of them.
-/

@[expose] public section

namespace Erdos1045.Word

open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ}

/-- The canonical graph and positive boundary order give the upper bound
on symmetries without making any assumption of optimality. -/
theorem Canonical.isometry_cases (h : Canonical z) (hm : 3 ≤ m) (ho : BoundaryOrder z)
    (p : Equiv.Perm (Fin (2 * m))) (hd : SameDistances z (z ∘ p)) :
    p 0 ∈ allowedTurns m ∧ ((∀ i, p i = i + p 0) ∨ (∀ i, p i = -i + p 0)) := by
  have hc := hd.contacts h.2.2
  have hcases := motion_order_cases ho p (hd.motion (h.2.1.ne (half_ne_zero m)))
  refine ⟨(canonical_diameter_shift hm h.2.2 _).mp ?_, hcases⟩
  rcases hcases with he | he
  · have hw : (fun i => z (i + p 0)) = z ∘ p := funext fun i => congrArg z (he i).symm
    rw [hw]
    exact hc
  · have hw : (fun i => z (i + p 0)) = (fun i => (z ∘ p) (-i)) := by
      funext i
      rw [Function.comp_apply, he (-i), neg_neg]
    rw [hw]
    simpa only [mirror_canonical] using hc.mirror

theorem Description.turn (h : Description z) {t : Fin (2 * m)} (ht : t ∈ allowedTurns m)
    (i : Fin (2 * m)) : z (i + t) = regular (2 * m) t * z i := by
  rw [mem_allowedTurns] at ht
  rcases ht with rfl | ⟨hd, rfl | rfl⟩
  · rw [add_zero, regular_zero, one_mul]
  · exact h.shift hd i
  · rw [← add_assoc, h.shift hd, h.shift hd i, regular_add, mul_assoc]

theorem Description.isometry_iff (h : Description z) (hm : 3 ≤ m)
    (p : Equiv.Perm (Fin (2 * m))) :
    SameDistances z (z ∘ p) ↔
      p 0 ∈ allowedTurns m ∧ ((∀ i, p i = i + p 0) ∨ (∀ i, p i = -i + p 0)) := by
  refine ⟨h.realization.canonical.isometry_cases hm h.realization.order p, ?_⟩
  rintro ⟨ht, he | he⟩ i j
  · rw [Function.comp_apply, Function.comp_apply, he i, he j, h.turn ht, h.turn ht,
      ← mul_sub, norm_mul, norm_regular, one_mul]
  · rw [Function.comp_apply, Function.comp_apply, he i, he j, h.turn ht, h.turn ht,
      ← mul_sub, norm_mul, norm_regular, one_mul, h.reversal, h.reversal, ← map_sub,
      Complex.norm_conj]

/-- A label shift with optional reversal. -/
def signedTurn (t : Fin (2 * m)) (b : Bool) : Equiv.Perm (Fin (2 * m)) :=
  if b then (Equiv.neg _).trans (Equiv.addRight t) else Equiv.addRight t

@[simp] theorem signedTurn_zero (t : Fin (2 * m)) (b : Bool) : signedTurn t b 0 = t := by
  cases b <;> simp [signedTurn]

theorem signedTurn_injective (hm : 3 ≤ m) {t u : Fin (2 * m)} {b c : Bool}
    (he : signedTurn t b = signedTurn u c) : t = u ∧ b = c := by
  have ht := Equiv.congr_fun he 0
  rw [signedTurn_zero, signedTurn_zero] at ht
  subst u
  have hn : -(1 : Fin (2 * m)) ≠ 1 := by
    intro hi
    have heq := congrArg Fin.val (neg_eq_iff_add_eq_zero.mp hi)
    have hone : (1 : Fin (2 * m)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add_eq_of_add_lt (by omega), Fin.val_zero] at heq
    omega
  have h₁ := Equiv.congr_fun he 1
  cases b <;> cases c <;> simp [signedTurn, hn, Ne.symm hn] at h₁ ⊢

theorem Description.signedTurn (h : Description z) (hm : 3 ≤ m)
    {t : Fin (2 * m)} (ht : t ∈ allowedTurns m) (b : Bool) :
    SameDistances z (z ∘ Word.signedTurn t b) := by
  rw [h.isometry_iff hm, signedTurn_zero]
  refine ⟨ht, ?_⟩
  cases b
  · exact .inl (fun _ => rfl)
  · exact .inr (fun _ => rfl)

/-- The number of permutations preserving all distances is exactly six
when three divides the half-order, and exactly two otherwise. -/
theorem Description.symmetry_count (h : Description z) (hm : 3 ≤ m) :
    Nat.card {p : Equiv.Perm (Fin (2 * m)) // SameDistances z (z ∘ p)} =
      if 3 ∣ m then 6 else 2 := by
  let f : ↥(allowedTurns m) × Bool →
      {p : Equiv.Perm (Fin (2 * m)) // SameDistances z (z ∘ p)} :=
    fun x => ⟨Word.signedTurn x.1.val x.2, h.signedTurn hm x.1.property x.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨t, b⟩ ⟨u, c⟩ he
    have htu : Word.signedTurn t.val b = Word.signedTurn u.val c := congrArg Subtype.val he
    obtain ⟨hv, hc⟩ := signedTurn_injective hm htu
    exact Prod.ext (Subtype.ext hv) hc
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨ht, he | he⟩ := (h.isometry_iff hm p).mp hp
    · exact ⟨(⟨p 0, ht⟩, false), Subtype.ext (Equiv.ext (fun i => (he i).symm))⟩
    · exact ⟨(⟨p 0, ht⟩, true), Subtype.ext (Equiv.ext (fun i => (he i).symm))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool,
    card_allowedTurns]
  split <;> rfl

end Erdos1045.Word
