module

public import Diameter.WordAll
public import Diameter.WordReady
public import Diameter.WordGridRegion
public import Diameter.FiltersCut

/-!
# The retained finite representatives after the spectral cutoff
-/

@[expose] public section

namespace Erdos1045.Word

open Filters

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

theorem Realization.retained (h : Realization s z) (hz : Optimal z)
    (hl : 17 ≤ m) (hu : m ≤ 63) (hr : GridRegion m) :
    ∃ r ∈ reps m, ∃ (e : Equiv.Perm (Fin (2 * m))) (w : Fin (2 * m) → ℂ),
      Optimal w ∧ Realization (word m r) w ∧ SameDistances (z ∘ e) w ∧
        (Balanced (word m r) ↔ Balanced s) := by
  obtain ⟨x,hx,rfl, r,hmem,ho⟩ := filter_word (by omega) hu h.anti
    (fun _ => (h.ready hz hr).cut hl hu)
  obtain ⟨e,w,hw,hd⟩ := h.orbit hx ho
  exact ⟨r,hmem,e,w,hd.optimal (hz.comp_perm e),hw,hd,balanced_orbit_iff hx ho⟩

omit [NeZero m] in
theorem headD_eq (hl : 8 ≤ m) (hu : m ≤ 63) : (reps m).headD 0 = firstCode m := by
  have hh := first_all hl hu
  cases he : reps m with
  | nil => rw [he] at hh; contradiction
  | cons a rs =>
    rw [he, List.head?_cons, Option.some.injEq] at hh
    exact hh

theorem selects_of_retained (hl : 17 ≤ m) (hu : m ≤ 63) (hr : GridRegion m)
    (hfirst : ∀ r ∈ reps m, ∀ x : Fin (2 * m) → ℂ,
      Filters.Ready (word m r) x (matchDirection x) (Tail.grid (Secant.center x)) →
      r = (reps m).headD 0) : Selects m := by
  intro s z hz h
  obtain ⟨r,hmem,_,w,hw,hw',_,hb⟩ := h.retained hz hl hu hr
  have ht := hfirst r hmem w (hw'.ready hw hr)
  apply hb.mp
  rw [ht, headD_eq (by omega) hu]
  exact firstCode_balanced (by omega)

theorem description_of_retained {L K : Secant.PairArray (2 * m)} {a₀ v : ℝ}
    {y : Stationary.State (2 * m)}
    (hl : 17 ≤ m) (hu : m ≤ 63) (hn : NoLong m) (hr : GridRegion m)
    (hw : GridWinner m y L K a₀ v)
    (he : ∀ x ∈ (reps m).tail, GridLoser m x) :
    Description (m := m) (Stationary.points y) :=
  description_secant_finite (by omega) hu hn hr hw
    (fun _ _ _ hz h => (h.ready hz hr).cut hl hu) he

end Erdos1045.Word
