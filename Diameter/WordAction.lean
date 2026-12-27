module

public import Diameter.WordGauge

/-!
# Relabeling in the centered positive gauge

A cyclic relabeling is compensated by the opposite regular rotation.
A reversal is compensated by complex conjugation. Both transformations
preserve boundary order, the gauge and the objective.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Finset
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

def rotate (t : Fin n) (z : Fin n → ℂ) (i : Fin n) :=
  conj (regular n t) * z (i + t)

def reflect (z : Fin n → ℂ) (i : Fin n) := conj (z (-i))

omit [NeZero n] in
theorem shift_order (ho : BoundaryOrder z) (t : Fin n) : BoundaryOrder (fun i => z (i + t)) := by
  intro i j k hij hjk
  apply ho.of_cyclic
  simp only [Fin.lt_def, Fin.val_add_eq_ite]
  split_ifs <;> omega

omit [NeZero n] in
theorem rotate_order (ho : BoundaryOrder z) (t : Fin n) : BoundaryOrder (rotate t z) := by
  intro i j k hij hjk
  have hu : ‖conj (regular n t)‖ = 1 := by rw [Complex.norm_conj, norm_regular]
  have he := orient_direct hu 0 (z (i + t)) (z (j + t)) (z (k + t))
  simp only [sub_zero] at he
  unfold rotate
  rw [he]
  exact shift_order ho t hij hjk

theorem orient_conj (a b c : ℂ) : orient (conj a) (conj b) (conj c) = orient a c b := by
  simp only [orient, planeDet, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

theorem reflect_order (ho : BoundaryOrder z) : BoundaryOrder (reflect z) := by
  intro i j k hij hjk
  have he (l : Fin n) : -l = l.rev + 1 := by rw [rev_slot, sub_add_cancel]
  unfold reflect
  rw [orient_conj, he i, he k, he j]
  exact (shift_order ho 1).of_cyclic
    (.inr (.inl ⟨Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij⟩))

theorem rotate_distances (z : Fin n → ℂ) (t : Fin n) :
    SameDistances (z ∘ Equiv.addRight t) (rotate t z) := by
  intro i j
  rw [rotate, rotate, ← mul_sub, norm_mul, Complex.norm_conj, norm_regular, one_mul]
  rfl

omit [NeZero n] in
theorem reflect_distances (z : Fin n → ℂ) : SameDistances (z ∘ Equiv.neg _) (reflect z) := by
  intro i j
  rw [reflect, reflect, ← map_sub, Complex.norm_conj]
  rfl

theorem rotate_optimal (h : Optimal z) (t : Fin n) : Optimal (rotate t z) :=
  (rotate_distances z t).optimal (h.comp_perm _)

omit [NeZero n] in
theorem reflect_optimal (h : Optimal z) : Optimal (reflect z) :=
  (reflect_distances z).optimal (h.comp_perm _)

theorem correlation_rotate (z : Fin n → ℂ) (t : Fin n) :
    correlation (rotate t z) = correlation z := by
  unfold correlation
  refine sum_equiv (Equiv.addRight t) (by simp) fun i _ => ?_
  change conj (regular n t) * z (i + t) * conj (regular n i) =
    z (i + t) * conj (regular n (i + t))
  rw [regular_add, map_mul]
  ring

theorem correlation_reflect (z : Fin n → ℂ) :
    correlation (reflect z) = conj (correlation z) := by
  rw [correlation, correlation, map_sum]
  refine sum_equiv (Equiv.neg _) (by simp) fun i _ => ?_
  change conj (z (-i)) * conj (regular n i) = conj (z (-i) * conj (regular n (-i)))
  rw [map_mul, starRingEnd_self_apply, conj_regular]

theorem Gauge.rotate (h : Gauge z) (t : Fin n) : Gauge (Word.rotate t z) := by
  have he : ∑ i, z (i + t) = ∑ i, z i := Equiv.sum_comp (Equiv.addRight t) z
  refine ⟨?_, by rw [correlation_rotate]; exact h.2.1, by rw [correlation_rotate]; exact h.2.2⟩
  unfold Word.rotate
  rw [← mul_sum, he, h.1, mul_zero]

theorem Gauge.reflect (h : Gauge z) : Gauge (Word.reflect z) := by
  have he : ∑ i, z (-i) = ∑ i, z i := Equiv.sum_comp (Equiv.neg _) z
  refine ⟨?_, ?_, ?_⟩
  · unfold Word.reflect
    rw [← map_sum, he, h.1, map_zero]
  · rw [correlation_reflect, Complex.conj_im, h.2.1, neg_zero]
  · rw [correlation_reflect, Complex.conj_re]
    exact h.2.2

variable {m : ℕ} [NeZero m] {x : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}

/-- Realizations are labeled in positive boundary order, centered and
oriented by the first Fourier coefficient. No extremality is imposed. -/
structure Realization (s : Fin (2 * m) → Bool) (x : Fin (2 * m) → ℂ) : Prop where
  anti : Anti s
  feasible : Feasible x
  injective : Function.Injective x
  contacts : Contacts s x
  order : BoundaryOrder x
  gauge : Gauge x

theorem Realization.canonical (h : Realization (Word.canonical m) x) : Canonical x :=
  ⟨h.feasible, h.injective, h.contacts⟩

theorem Realization.rotate (h : Realization s x) (t : Fin (2 * m)) :
    Realization (fun i => s (i + t)) (Word.rotate t x) := by
  have hd := rotate_distances x t
  have hn : conj (regular (2 * m) t) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [Complex.norm_conj, norm_regular]; exact one_ne_zero
  refine ⟨h.anti.shift t, hd.feasible (h.feasible.comp_perm _), ?_, hd.contacts (h.contacts.shift t),
    rotate_order h.order t, h.gauge.rotate t⟩
  intro i j he
  exact add_right_cancel (h.injective (mul_left_cancel₀ hn he))

theorem Realization.reflect (h : Realization s x) :
    Realization (mirror s) (Word.reflect x) := by
  have hd := reflect_distances x
  refine ⟨h.anti.mirror, hd.feasible (h.feasible.comp_perm _), ?_, hd.contacts h.contacts.mirror,
    reflect_order h.order, h.gauge.reflect⟩
  intro i j he
  exact neg_injective (h.injective ((starRingEnd ℂ).injective he))

theorem Realization.exists_canonical (h : Realization s x) (hs : Balanced s) :
    ∃ t : Fin (2 * m), Realization (Word.canonical m) (Word.rotate t x) := by
  obtain ⟨t, ht⟩ := hs.to_canonical
  exact ⟨t, (show (fun i => s (i + t)) = Word.canonical m from funext ht) ▸ h.rotate t⟩

theorem Realization.mirror_canonical (h : Realization (Word.canonical m) x) :
    Realization (Word.canonical m) (Word.reflect x) := by
  simpa only [Word.mirror_canonical] using h.reflect

theorem Realization.third_canonical (h : Realization (Word.canonical m) x) (hm : 3 ∣ m) :
    Realization (Word.canonical m) (Word.rotate (third m) x) := by
  have he : (fun i => Word.canonical m (i + third m)) = Word.canonical m :=
    funext (canonical_third hm _ rfl)
  simpa only [he] using h.rotate (third m)

theorem realize_normalize (hm : 2 ≤ m) (hz : Optimal x) (ho : BoundaryOrder x)
    (hs : Anti s) (hc : Contacts s x) :
    Optimal (normalize x) ∧ Realization s (normalize x) := by
  obtain ⟨hg, hb, hd⟩ := normalize_ccw hm ho
  have hopt := hd.optimal hz
  exact ⟨hopt, hs, hopt.1, hopt.injective, hd.contacts hc, hb, hg⟩

end Erdos1045.Word
