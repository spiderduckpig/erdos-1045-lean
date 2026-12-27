module

public import Diameter.AlgebraGeometry
public import Mathlib.Data.Fintype.Perm
import Diameter.BuildAfterSaturationSineDegree

/-!
# Counting canonical boundary labelings

Choose the counterclockwise enumerations of a configuration whose
prescribed diameters are the canonical ones. Only cyclic shifts
preserving the balanced word can relate two such enumerations.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Finset
open scoped Classical

variable {m : ℕ} [NeZero m] {x : Fin (2*m) → ℂ}

/-- All labelings with the canonical counterclockwise contacts. -/
def placements (x : Fin (2*m) → ℂ) : Finset (Equiv.Perm (Fin (2*m))) :=
  univ.filter fun e => BoundaryOrder (x ∘ e) ∧ Contacts (canonical m) (x ∘ e)

theorem mem_placements {e : Equiv.Perm (Fin (2*m))} :
    e ∈ placements x ↔ BoundaryOrder (x ∘ e) ∧ Contacts (canonical m) (x ∘ e) := by
  simp only [placements, mem_filter, mem_univ, true_and]

theorem placements_eq (hm : 3 ≤ m) {e : Equiv.Perm (Fin (2*m))}
    (he : e ∈ placements x) :
    placements x = (allowedTurns m).image (fun t => (Equiv.addRight t).trans e) := by
  obtain ⟨ho, hc⟩ := mem_placements.mp he
  ext q
  rw [mem_placements, mem_image]
  constructor
  · rintro ⟨hq, hd⟩
    let p := q.trans e.symm
    have heq : (x ∘ e) ∘ p = x ∘ q := by
      funext i
      simp only [p, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    have hrot := order_shift ho p (by rw [heq]; exact hq)
    have hturn : (Equiv.addRight (p 0)).trans e = q := by
      apply Equiv.ext
      intro i
      change e (i + p 0) = q i
      rw [← hrot]
      exact e.apply_symm_apply (q i)
    refine ⟨p 0, (canonical_diameter_shift hm hc _).mp ?_, hturn⟩
    rw [← hturn] at hd
    exact hd
  · rintro ⟨t, ht, rfl⟩
    exact ⟨shift_order ho t, (canonical_diameter_shift hm hc t).mpr ht⟩

theorem card_placements (hm : 3 ≤ m) (h : (placements x).Nonempty) :
    (placements x).card = if 3 ∣ m then 3 else 1 := by
  obtain ⟨e, he⟩ := h
  have hi : Function.Injective (fun t => (Equiv.addRight t).trans e) := by
    intro t u htu
    have h₀ := Equiv.congr_fun htu 0
    change e (0 + t) = e (0 + u) at h₀
    exact add_left_cancel (e.injective h₀)
  rw [placements_eq hm he, card_image_of_injective _ hi, card_allowedTurns]

theorem placement_realizes (hm : 2 ≤ m) (hx : Optimal x)
    {e : Equiv.Perm (Fin (2*m))} (he : e ∈ placements x) :
    Optimal (normalize (x ∘ e)) ∧ Realization (canonical m) (normalize (x ∘ e)) := by
  obtain ⟨ho, hc⟩ := mem_placements.mp he
  exact realize_normalize hm (hx.comp_perm e) ho (anti_canonical m) hc

/-- The number of distance symmetries is bounded by twice the number
of canonical counterclockwise labelings. No optimality is needed. -/
theorem Canonical.symmetry_le (h : Canonical x) (hm : 3 ≤ m) (ho : BoundaryOrder x) :
    Nat.card {p : Equiv.Perm (Fin (2*m)) // SameDistances x (x ∘ p)} ≤
      if 3 ∣ m then 6 else 2 := by
  have ht : ∀ p : {p : Equiv.Perm (Fin (2*m)) // SameDistances x (x ∘ p)},
      ∃ a : ↥(allowedTurns m) × Bool, signedTurn a.1.val a.2 = p.val := by
    rintro ⟨p, hp⟩
    obtain ⟨hs, he | he⟩ := h.isometry_cases hm ho p hp
    · exact ⟨(⟨p 0, hs⟩, false), Equiv.ext (fun i => (he i).symm)⟩
    · exact ⟨(⟨p 0, hs⟩, true), Equiv.ext (fun i => (he i).symm)⟩
  let f := fun p => (ht p).choose
  have hf (p) : signedTurn (f p).1.val (f p).2 = p.val := (ht p).choose_spec
  have hi : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    rw [← hf p, ← hf q, he]
  refine (Nat.card_le_card_of_injective f hi).trans ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_bool, card_allowedTurns]
  split <;> decide

end Erdos1045.Word
