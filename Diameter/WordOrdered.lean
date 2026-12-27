module

public import Diameter.WordAxis
public import Diameter.WordFilter
public import Diameter.WordRephase
public import Diameter.AlgebraGeometry

/-!
# Recovering all fixed-order optima from a single described polygon

Boundary order removes arbitrary permutations. The centered positive
gauge removes translations and direct rotations. What remains is the
cyclic choice of the first vertex, modulo the periods of the contact word.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {x y z : Fin (2 * m) → ℂ}

theorem rotate_add (t u : Fin (2 * m)) (z : Fin (2 * m) → ℂ) :
    rotate (t + u) z = rotate t (rotate u z) := by
  funext i
  rw [rotate, rotate, rotate, regular_add, map_mul, mul_assoc, add_assoc]

theorem Description.fixed_turn (d : Description z)
    {t : Fin (2 * m)} (ht : t ∈ allowedTurns m) : rotate t z = z := by
  funext i
  rw [rotate, d.turn ht, ← mul_assoc, Complex.conj_mul', norm_regular]
  simp

theorem Description.gauge_order (d : Description z) (hx : Optimal x)
    (ho : BoundaryOrder x) (hg : Gauge x) : ∃ t, x = rotate t z := by
  obtain ⟨e, p, u, hu, he⟩ := (d.direct_iff x).mp hx
  have he' : BoundaryOrder (x ∘ e) := order_direct d.realization.order hu he
  have hh := order_shift ho e he'
  let t := -e 0
  have hunit : ‖u * regular (2 * m) t‖ = 1 := by rw [norm_mul, hu, norm_regular, one_mul]
  refine ⟨t, hg.eq_of_spins (d.realization.gauge.rotate t) (show ‖(1 : ℂ)‖ = 1 from norm_one) hunit
    (c := p) (fun i => ?_)⟩
  have h := he (i + t)
  rw [hh, add_assoc, show t + e 0 = 0 from neg_add_cancel _, add_zero] at h
  rw [one_mul, h, rotate, ← mul_assoc, mul_assoc u, Complex.mul_conj', norm_regular]
  simp [add_comm]

theorem Description.noLong (d : Description z) (hm : 2 ≤ m) : NoLong m := by
  apply (noLong_iff_realization hm).mpr
  intro x hx ho hg
  obtain ⟨t, rfl⟩ := d.gauge_order hx ho hg
  have hr := d.realization.rotate t
  exact ⟨_, hr, fun _ h => Contacts.unique hm h.contacts hr.contacts⟩

theorem Description.selects (d : Description z) (hm : 3 ≤ m) : Selects m := by
  intro s x hx hr
  obtain ⟨t, rfl⟩ := d.gauge_order hx hr.order hr.gauge
  rw [Contacts.unique (by omega) hr.contacts (d.realization.rotate t).contacts]
  exact (balanced_canonical hm).shift t

theorem Description.equal_turns (d : Description z) (hm : 3 ≤ m) (t u : Fin (2 * m)) :
    rotate t z = rotate u z ↔ t - u ∈ allowedTurns m := by
  constructor
  · intro h
    have ht := d.realization.rotate t
    rw [h] at ht
    have he := Contacts.unique (by omega) ht.contacts (d.realization.rotate u).contacts
    apply (canonical_period_iff hm _).mp
    intro i
    have he' := congrFun he (i - u)
    rw [sub_add_cancel] at he'
    rw [show i + (t - u) = i - u + t by abel]
    exact he'
  · intro h
    calc
      rotate t z = rotate (u + (t - u)) z := by rw [show u + (t - u) = t by abel]
      _ = rotate u z := by rw [rotate_add, d.fixed_turn h]

theorem Description.unique_word (d : Description z) (hm : 3 ≤ m)
    (hx : Optimal x) (hrx : Realization s x) (hy : Optimal y) (hry : Realization s y) :
    x = y := by
  obtain ⟨t, rfl⟩ := d.gauge_order hx hrx.order hrx.gauge
  obtain ⟨u, rfl⟩ := d.gauge_order hy hry.order hry.gauge
  have ht := Contacts.unique (by omega) (d.realization.rotate t).contacts hrx.contacts
  have hu := Contacts.unique (by omega) (d.realization.rotate u).contacts hry.contacts
  apply (d.equal_turns hm t u).mpr
  apply (canonical_period_iff hm _).mp
  intro i
  have he := congrFun (ht.trans hu.symm) (i - u)
  rw [sub_add_cancel] at he
  rw [show i + (t - u) = i - u + t by abel]
  exact he

theorem Description.unique_description (d : Description z) (hm : 3 ≤ m) :
    ∃! x : Fin (2 * m) → ℂ, Description x :=
  ⟨z, d, fun _ h => d.unique_word hm h.optimal h.realization d.optimal d.realization⟩

theorem Description.balanced_iff (d : Description z) (hm : 3 ≤ m) :
    Balanced s ↔ ∃! x, Optimal x ∧ Realization s x := by
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := hs.to_canonical
    have he : (fun i => canonical m (i + -t)) = s := by
      funext i
      rw [← ht, add_assoc, neg_add_cancel, add_zero]
    have hr := d.realization.rotate (-t)
    rw [he] at hr
    have ho := rotate_optimal d.optimal (-t)
    exact ⟨_, ⟨ho, hr⟩, fun _ h => d.unique_word hm h.1 h.2 ho hr⟩
  · rintro ⟨x, ⟨hx, hr⟩, _⟩
    exact d.selects hm _ _ hx hr

/-- The coordinates require only field operations on any optimally placed
copy. No root of unity or square root is needed in this reconstruction. -/
theorem Description.axis_formula (d : Description z) (hm : 3 ≤ m)
    (hx : Optimal x) (ho : BoundaryOrder x) (hc : Contacts (canonical m) x)
    (i : Fin (2 * m)) :
    z i = 2 * (x i - centroid x) / (x 0 - x (half m)) := by
  obtain ⟨hy, hr⟩ := realize_normalize (by omega) hx ho (anti_canonical m) hc
  have he := d.unique_word hm hy hr d.optimal d.realization
  have h₂ := d.first_diameter (by omega)
  rw [← he, normalize, normalize, ← mul_sub, sub_sub_sub_cancel_right] at h₂
  have hne : x 0 - x (half m) ≠ 0 :=
    sub_ne_zero.mpr (hx.injective.ne (half_ne_zero m).symm)
  rw [← he, normalize, eq_div_iff hne, ← h₂]
  ring

end Erdos1045.Word
