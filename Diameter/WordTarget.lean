module

public import Diameter.WordAction
public import Diameter.WordEdges
public import Diameter.ConvexOptimal
public import Diameter.GraphConvex
public import Diameter.GraphWord
import Diameter.BuildAfterGraphOptimal

/-!
# Reduction of the even-order geometric statement to the canonical comparison

The inputs are full contact count, opposite contacts, sign selection
and the comparison on the canonical word. Every normalization and all
claims about the resulting graph and isometries are derived here.
-/

@[expose] public section

namespace Erdos1045.Word

open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ}

/-- Full geometric conclusion for a single candidate in the positive gauge. -/
structure Description (z : Fin (2 * m) → ℂ) : Prop where
  realization : Realization (canonical m) z
  optimal : Optimal z
  value : M (2 * m) = Δ z
  unique : ∀ x, Optimal x ↔ ∃ e : Equiv.Perm (Fin (2 * m)), Motion (x ∘ e) z
  graph : ThreeLeaf z (2 * width m - 1) (2 * (m - 2 * width m) - 1) (2 * width m - 1)
  reflection : Reflection z
  reversal : ∀ i, z (-i) = conj (z i)
  rotation : 3 ∣ m → ThirdTurn z
  shift : 3 ∣ m → ∀ i, z (i + third m) = regular (2 * m) (third m) * z i

theorem Description.graph_of_optimal (h : Description z) {x : Fin (2 * m) → ℂ} (hx : Optimal x) :
    ThreeLeaf x (2 * width m - 1) (2 * (m - 2 * width m) - 1) (2 * width m - 1) := by
  obtain ⟨e, he⟩ := (h.unique x).mp hx
  obtain ⟨hp, hq, hr, hn, d, hd⟩ := h.graph
  apply ThreeLeaf.reindex e
  refine ⟨hp, hq, hr, hn, d, fun i j => ?_⟩
  rw [← he.sameDistances (d i) (d j), hd]

/-- Select the normalized canonical representative, preserving the entire
distance matrix up to a permutation of labels. -/
theorem reduce_optimal (hm : 3 ≤ m)
    (hfull : ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → (diameterEdges x).card = 2 * m)
    (hmatch : ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Gauge x →
      (diameterEdges x).card = 2 * m → ∀ i, ‖x i - x (i + half m)‖ = 2)
    (hselect : ∀ s x, Optimal x → Realization (m := m) s x → Balanced s)
    (hz : Optimal z) :
    ∃ (e : Equiv.Perm (Fin (2 * m))) (y : Fin (2 * m) → ℂ),
      Optimal y ∧ Realization (canonical m) y ∧ SameDistances (z ∘ e) y := by
  obtain ⟨e, ho, hop⟩ := hz.exists_boundaryOrder (by omega)
  obtain ⟨hg, hb, hd⟩ := normalize_ccw (by omega) ho
  have hy := hd.optimal hop
  have hcard := hfull _ hy hb
  have hmatch' := hmatch _ hy hb hg hcard
  have ht := diameterGraph_thrackle hy.1 hy.injective hb
  obtain ⟨s, hs, hc⟩ := exists_anti_contacts ht hcard (by omega)
    (fun i => ⟨i + half m, hmatch' i, by rw [add_sub_cancel_left, val_half]⟩)
  have hr : Realization s (normalize (z ∘ e)) := ⟨hs, hy.1, hy.injective, hc, hb, hg⟩
  obtain ⟨t, hw⟩ := hr.exists_canonical (hselect s _ hy hr)
  exact ⟨(Equiv.addRight t).trans e, _, rotate_optimal hy t, hw,
    (hd.reindex (Equiv.addRight t)).trans (rotate_distances _ _)⟩

/-- Labeled uniqueness in this one gauge implies global uniqueness modulo
rigid motions and labels. In the chosen coordinates the reflection axis
is the real axis and the order-three rotation is multiplication by a
specified root of unity. -/
theorem description_of_unique (hm : 3 ≤ m)
    (hrepr : ∀ x : Fin (2 * m) → ℂ, Optimal x →
      ∃ (e : Equiv.Perm (Fin (2 * m))) (y : Fin (2 * m) → ℂ),
        Optimal y ∧ Realization (canonical m) y ∧ SameDistances (x ∘ e) y)
    (hu : ∀ y, Optimal y → Realization (canonical m) y → y = z) : Description z := by
  obtain ⟨x, hx⟩ := exists_optimal (2 * m)
  obtain ⟨_, y, ho, hr, _⟩ := hrepr x hx
  have hyz := hu y ho hr
  subst z
  have hf := hu _ (reflect_optimal ho) hr.mirror_canonical
  have ht (hd : 3 ∣ m) := hu _ (rotate_optimal ho (third m)) (hr.third_canonical hd)
  refine ⟨hr, ho, ho.2.symm, ?_, hr.canonical.threeLeaf hm, ?_, ?_, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨p, q, hq, hc, he⟩ := hrepr w hw
      rw [hu q hq hc] at he
      exact ⟨p, he.motion ((hw.comp_perm p).injective.ne (half_ne_zero m))⟩
    · rintro ⟨p, hp⟩
      have hw := hp.sameDistances.symm.optimal ho
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using hw.comp_perm p.symm
  · apply reflection_of_distances (by omega) ho.injective
    have he := reflect_distances y
    rw [hf] at he
    exact he.symm
  · intro i
    apply (starRingEnd ℂ).injective
    rw [starRingEnd_self_apply]
    exact congrFun hf i
  · intro hd
    apply thirdTurn_of_distances hd ho.injective
    have he := rotate_distances y (third m)
    rw [ht hd] at he
    exact he.symm
  · intro hd i
    have hi : conj (regular (2 * m) (third m)) * y (i + third m) = y i := congrFun (ht hd) i
    rw [← hi, ← mul_assoc, Complex.mul_conj', norm_regular]
    simp

/-- A sharp comparison with a feasible candidate on any proven localization
region suffices. The candidate need only be injective and feasible. -/
theorem description_of_comparison (hm : 3 ≤ m)
    (hfull : ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → (diameterEdges x).card = 2 * m)
    (hmatch : ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Gauge x →
      (diameterEdges x).card = 2 * m → ∀ i, ‖x i - x (i + half m)‖ = 2)
    (hselect : ∀ s x, Optimal x → Realization (m := m) s x → Balanced s)
    (P : (Fin (2 * m) → ℂ) → Prop)
    (hlocal : ∀ x, Optimal x → Realization (canonical m) x → P x)
    (hf : Feasible z) (hi : Function.Injective z)
    (hcmp : ∀ x, Realization (canonical m) x → P x →
      Real.log (Δ z) ≤ Real.log (Δ x) → x = z) : Description z := by
  apply description_of_unique hm (fun _ => reduce_optimal hm hfull hmatch hselect)
  intro y ho hr
  exact hcmp y hr (hlocal y ho hr) (Real.log_le_log (Δ_pos_iff.mpr hi) (ho.maximal hf))

end Erdos1045.Word
