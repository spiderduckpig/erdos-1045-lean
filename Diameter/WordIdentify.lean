module

public import Diameter.WordOrdered
public import Diameter.WordSelection

/-!
# Identifying an ordered optimum from its leaves

Once a polygon is described, the labels with a single diameter partner
determine its entire distance matrix in boundary order. In the positive
gauge they determine all the coordinates.
-/

@[expose] public section

namespace Erdos1045.Word

theorem SameDistances.leaves_eq {n : ℕ} {x y : Fin n → ℂ} (h : SameDistances x y) :
    leaves x = leaves y := by
  ext i
  rw [mem_leaves, mem_leaves]
  have hd : ∀ i j, ‖y i - y j‖ = ‖x i - x j‖ := h
  simp_rw [hd]

variable {m : ℕ} [NeZero m] {x y z : Fin (2 * m) → ℂ}

theorem Description.leaves_iff_normalize (d : Description z) (hm : 3 ≤ m)
    (hx : Optimal x) (ho : BoundaryOrder x) (hy : Optimal y) (hp : BoundaryOrder y) :
    leaves x = leaves y ↔ normalize x = normalize y := by
  have hl := d.noLong (by omega)
  constructor
  · intro he
    obtain ⟨s, ⟨hs, hc⟩, _⟩ := hl.ordered (by omega) ho hx
    obtain ⟨t, ⟨ht, hd⟩, _⟩ := hl.ordered (by omega) hp hy
    have hst := hc.eq_of_leaves hd hs ht he
    subst t
    obtain ⟨hx', hr⟩ := realize_normalize (by omega) hx ho hs hc
    obtain ⟨hy', hu⟩ := realize_normalize (by omega) hy hp ht hd
    exact d.unique_word hm hx' hr hy' hu
  · intro he
    have ha := (normalize_ccw (by omega) ho).2.2.leaves_eq
    have hb := (normalize_ccw (by omega) hp).2.2.leaves_eq
    rw [ha, hb, he]

theorem Description.leaves_iff_distances (d : Description z) (hm : 3 ≤ m)
    (hx : Optimal x) (ho : BoundaryOrder x) (hy : Optimal y) (hp : BoundaryOrder y) :
    leaves x = leaves y ↔ SameDistances x y := by
  refine ⟨fun he => ?_, fun h => h.leaves_eq⟩
  have ha := (normalize_ccw (by omega) ho).2.2
  rw [(d.leaves_iff_normalize hm hx ho hy hp).mp he] at ha
  exact ha.trans (normalize_ccw (by omega) hp).2.2.symm

theorem Description.leaves_iff_equal (d : Description z) (hm : 3 ≤ m)
    (hx : Optimal x) (ho : BoundaryOrder x) (hg : Gauge x)
    (hy : Optimal y) (hp : BoundaryOrder y) (hq : Gauge y) :
    leaves x = leaves y ↔ x = y := by
  rw [d.leaves_iff_normalize hm hx ho hy hp, normalize_fixed hg, normalize_fixed hq]

end Erdos1045.Word
