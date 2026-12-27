module

public import Diameter.SmallMotion
public import Diameter.WordIsometry
public import Diameter.WordRephase

/-!
# Reflection from a rigid contact chart

For the two small asymmetric triples of gaps the canonical word has no
nontrivial period. A reversed contact chart can be rotated back to the
winning word. Angle rigidity then identifies the reflected configuration
by a direct isometry. The boundary order and the period test determine
the labels, and the positive gauge determines the isometry.
-/

@[expose] public section

namespace Erdos1045.Small

open Sine
open scoped ComplexConjugate

section

variable {n : ℕ} [NeZero n] {z w : Fin n → ℂ} {c : List ℕ}

private theorem direct_of_slots (p : Chart z) (q : Chart w)
    (h : p.slotsFn = q.slotsFn) :
    ∃ (e : Equiv.Perm (Fin n)) (a u : ℂ), ‖u‖ = 1 ∧ ∀ i, w (e i) = a + u * z i := by
  have hp : p.scale ≠ 0 := norm_pos_iff.mp (by rw [p.scale_norm]; norm_num)
  have hq : q.scale ≠ 0 := norm_pos_iff.mp (by rw [q.scale_norm]; norm_num)
  let u := q.scale / p.scale
  refine ⟨p.σ.symm.trans q.σ, q.origin - u * p.origin, u, ?_, ?_⟩
  · dsimp only [u]
    rw [norm_div, p.scale_norm, q.scale_norm]
    norm_num
  intro i
  obtain ⟨j, rfl⟩ := p.σ.surjective i
  rw [Equiv.trans_apply, p.σ.symm_apply_apply]
  have hj : (z (p.σ j) - p.origin) / p.scale = (w (q.σ j) - q.origin) / q.scale := by
    simpa only [Chart.slotsFn, Chart.site, Fin.cast_val_eq_self] using congrFun h j
  have he : w (q.σ j) - q.origin = u * (z (p.σ j) - p.origin) := by
    dsimp only [u]
    rw [div_mul_eq_mul_div, eq_div_iff hp]
    exact ((div_eq_div_iff hp hq).mp hj).symm.trans (mul_comm _ _)
  calc
    _ = w (q.σ j) - q.origin + q.origin := (sub_add_cancel _ _).symm
    _ = _ := by rw [he]; ring

theorem reflect_chart (hn : 3 ≤ n) (hz : Optimal z) (s : Seed z c)
    (k : ℕ) (hk : c.reverse.rotate k = c)
    (pick : ∀ {x : Fin n → ℂ}, (p : Chart x) → List.ofFn p.c ∈ words n → Optimal x →
      List.ofFn p.c = c)
    (rigid : ∀ {x : Fin n → ℂ}, (p : Chart x) → List.ofFn p.c = c → Optimal x →
      ∀ i, i < n → p.t i = s.t i) :
    ∃ (e : Equiv.Perm (Fin n)) (a u : ℂ), ‖u‖ = 1 ∧
      ∀ i, Word.reflect z (e i) = a + u * z i := by
  let Has (x : Fin n → ℂ) := ∃ p : Chart x, List.ofFn p.c = c
  have hboth : Has z ∧ Has (Sine.mirror z) := by
    obtain ⟨v, hv, ho, d, hd, hw⟩ := exists_canonical_mirror hz hn
    have he := pick d hw ho
    obtain ⟨b, hb, hbr⟩ := d.reverse_word ho hn hd
    obtain ⟨f, _, hf⟩ := b.rotate_word (optimal_mirror ho) hn hb k
    rw [hbr, he, hk] at hf
    have hpair : Has v ∧ Has (Sine.mirror v) := ⟨⟨d, he⟩, ⟨f, hf⟩⟩
    rcases hv with rfl | hm
    · exact hpair
    · rw [hm, mirror_mirror] at hpair
      exact hpair.symm
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hboth
  have hs := (p.slotsFn_eq_seed s hp (rigid p hp hz)).trans
    (q.slotsFn_eq_seed s hq (rigid q hq (optimal_mirror hz))).symm
  obtain ⟨e, a, u, hu, he⟩ := direct_of_slots p q hs
  refine ⟨e.trans (Equiv.neg _), a, u, hu, fun i => ?_⟩
  change conj (z (- -(e i))) = _
  rw [neg_neg]
  exact he i

end

open Word

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ}

theorem reflect_fixed (hm : 3 ≤ m) (ht : ¬3 ∣ m)
    (hr : Realization (Word.canonical m) z)
    (h : ∃ (e : Equiv.Perm (Fin (2*m))) (a u : ℂ), ‖u‖ = 1 ∧
      ∀ i, Word.reflect z (e i) = a + u * z i) : Word.reflect z = z := by
  obtain ⟨e, a, u, hu, he⟩ := h
  have hr' := hr.mirror_canonical
  have hd : SameDistances z (Word.reflect z ∘ e) :=
    Motion.sameDistances ⟨a, u, hu, Or.inl he⟩
  have hb : BoundaryOrder (Word.reflect z ∘ e) := order_direct hr.order hu he
  have hshift := order_shift hr'.order e hb
  have ha : (fun i => Word.reflect z (i + e 0)) = Word.reflect z ∘ e :=
    funext (fun i => congrArg (Word.reflect z) (hshift i).symm)
  have hturn : e 0 ∈ allowedTurns m := by
    apply (canonical_diameter_shift hm hr'.contacts _).mp
    rw [ha]
    exact hd.contacts hr.contacts
  have h₀ := ((mem_allowedTurns _).mp hturn).resolve_right (fun h => ht h.1)
  apply hr'.gauge.eq_of_spins hr.gauge (u := 1) (v := u) (c := a) (norm_one) hu
  intro i
  have hi := he i
  rw [hshift i, h₀, add_zero] at hi
  rw [one_mul, hi, add_comm]

theorem description_of_reflect (hm : 3 ≤ m) (ht : ¬3 ∣ m)
    (hr : Realization (Word.canonical m) z) (hz : Optimal z)
    (hmatch : ∀ {x : Fin (2*m) → ℂ}, Optimal x → Matches x z)
    (hf : Word.reflect z = z) : Description z := by
  refine ⟨hr, hz, hz.2.symm, classification hz hmatch, hr.canonical.threeLeaf hm,
    ?_, ?_, fun h => (ht h).elim, fun h => (ht h).elim⟩
  · apply reflection_of_distances (by omega) hz.injective
    have he := reflect_distances z
    rw [hf] at he
    exact he.symm
  · intro i
    apply (starRingEnd ℂ).injective
    rw [starRingEnd_self_apply]
    exact congrFun hf i

end Erdos1045.Small
