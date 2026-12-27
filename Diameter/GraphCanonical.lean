module

public import Diameter.GraphDihedral
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical charts for optima of order at least three
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem Chart.mem_compositions (d : Chart z) : List.ofFn d.c ∈ compositions n := by
  apply Sine.mem_compositions
  · rw [List.sum_ofFn,d.sum_c]
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact d.c_pos i

/-- A word attained with the original labeling and possibly reversed orientation. -/
def Realized (z : Fin n → ℂ) (c : List ℕ) : Prop :=
  ∃ w : Fin n → ℂ, (w = z ∨ w = mirror z) ∧ Optimal w ∧
    ∃ d : Chart w, d.h = (core (diameterGraph w)).card ∧ List.ofFn d.c = c

theorem Realized.mem {c : List ℕ} (h : Realized z c) : c ∈ compositions n := by
  obtain ⟨w,_,_,d,_,rfl⟩ := h
  exact d.mem_compositions

theorem Realized.rotate {c : List ℕ} (h : Realized z c) (hn : 3 ≤ n) (i : ℕ) :
    Realized z (c.rotate i) := by
  obtain ⟨w,hw,ho,d,hh,rfl⟩ := h
  exact ⟨w,hw,ho,d.rotate_word ho hn hh i⟩

theorem Realized.reverse {c : List ℕ} (h : Realized z c) (hn : 3 ≤ n) :
    Realized z c.reverse := by
  obtain ⟨w,hw,ho,d,hh,rfl⟩ := h
  refine ⟨mirror w,?_,optimal_mirror ho,d.reverse_word ho hn hh⟩
  rcases hw with rfl | rfl
  · exact .inr rfl
  exact .inl (mirror_mirror z)

theorem exists_realized (hz : Optimal z) (hn : 3 ≤ n) : ∃ c, Realized z c := by
  obtain ⟨d⟩ := hz.sine_chart hn
  obtain ⟨e,_,hh⟩ := chart_center hz hn (d.V_mem_core 0)
  exact ⟨List.ofFn e.c,z,.inl rfl,hz,e,hh,rfl⟩

theorem exists_realized_min (hz : Optimal z) (hn : 3 ≤ n) :
    ∃ c, Realized z c ∧ ∀ l, Realized z l → c ≤ l := by
  classical
  let s := (compositions n).toFinset.filter (Realized z)
  have hs (c) : c ∈ s ↔ Realized z c := by
    rw [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun h => ⟨h.mem,h⟩⟩
  obtain ⟨c,hc⟩ := exists_realized hz hn
  have hne : s.Nonempty := ⟨c,(hs _).mpr hc⟩
  exact ⟨s.min' hne,(hs _).mp (s.min'_mem hne),fun l hl => s.min'_le l ((hs _).mpr hl)⟩

theorem exists_canonical_mirror (hz : Optimal z) (hn : 3 ≤ n) :
    ∃ w : Fin n → ℂ, (w = z ∨ w = mirror z) ∧ Optimal w ∧
      ∃ d : Chart w, d.h = (core (diameterGraph w)).card ∧ List.ofFn d.c ∈ words n := by
  obtain ⟨c,hc,hmin⟩ := exists_realized_min hz hn
  have hm := hc.mem
  have hr (i) := hmin _ (hc.rotate hn i)
  have hf (i) := hmin _ ((hc.reverse hn).rotate hn i)
  obtain ⟨w,hw,ho,d,hh,rfl⟩ := hc
  refine ⟨w,hw,ho,d,hh,mem_words hm ?_ ?_ hr hf⟩
  · simpa only [List.length_ofFn] using d.h_min
  simpa only [List.length_ofFn] using d.h_odd

theorem exists_canonical (hz : Optimal z) (hn : 3 ≤ n) :
    ∃ w : Fin n → ℂ, Optimal w ∧ ∃ d : Chart w, List.ofFn d.c ∈ words n := by
  obtain ⟨w,_,hw,d,_,hd⟩ := exists_canonical_mirror hz hn
  exact ⟨w,hw,d,hd⟩

end Erdos1045.Sine
