module

public import Diameter.GraphTurn
public import Diameter.GraphWords
public import Diameter.SaturationSine
public import Diameter.SaturationSineDegree

/-!
# Changing the initial vertex and reflecting a sine chart

The two core neighbors of any center are determined in order by the sign
of the turn. Their order is reversed by complex conjugation. The degree
of a center then determines the corresponding block length.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle
open scoped ComplexConjugate Classical

variable {n : ℕ} {z : Fin n → ℂ}

def mirror (z : Fin n → ℂ) : Fin n → ℂ := fun i => conj (z i)

theorem mirror_mirror (z : Fin n → ℂ) : mirror (mirror z) = z := by
  funext i
  simp [mirror]

theorem mirror_dist (z : Fin n → ℂ) (a b : Fin n) :
    ‖mirror z a - mirror z b‖ = ‖z a - z b‖ := by
  simp only [mirror,← map_sub,Complex.norm_conj]

theorem optimal_mirror (hz : Optimal z) : Optimal (mirror z) := by
  constructor
  · intro a b
    rw [mirror_dist]
    exact hz.1 a b
  simp only [Δ,mirror_dist]
  exact hz.2

theorem graph_mirror (z : Fin n → ℂ) : diameterGraph (mirror z) = diameterGraph z := by
  ext i j
  rw [diameterGraph_adj,diameterGraph_adj,mirror_dist]

theorem pair_mirror {a b c : Fin n} (h : Pair z a b c) : Pair (mirror z) a c b := by
  rw [Pair,graph_mirror]
  refine ⟨h.2.1,h.1,?_⟩
  have he : orient (mirror z a) (mirror z c) (mirror z b) = orient (z a) (z b) (z c) := by
    simp only [mirror,orient,planeDet,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [he]
  exact h.2.2

variable [NeZero n]

theorem chart_center (hz : Optimal z) (hn : 3 ≤ n) {a : Fin n}
    (ha : a ∈ core (diameterGraph z)) :
    ∃ d : Chart z, d.V 1 = a ∧ d.h = (core (diameterGraph z)).card := by
  obtain ⟨d,_,hh,hv⟩ := hz.sine_chart_at hn ha
  refine ⟨d,hz.injective ?_,hh⟩
  have h := (d.V_normalized (j := 1) (by have := d.h_min; omega)).trans hv
  have hd : d.scale ≠ 0 := norm_pos_iff.mp (by rw [d.scale_norm]; norm_num)
  exact sub_left_inj.mp ((div_left_inj' hd).mp h)

namespace Chart

variable (d : Chart z)

theorem c_degree (hz : Optimal z) (hn : 3 ≤ n) (j : Fin d.h) :
    d.c j + 1 = (partners (diameterGraph z) univ (d.V (j.val+1))).card := by
  rw [← d.V_degree (hz.diameterEdges_card_any hn)]
  congr 1
  ext i
  simp only [mem_partners,SimpleGraph.mem_neighborFinset,mem_univ,true_and]

theorem V_shift {e : Chart z} (hi : Function.Injective z) (i : ℕ)
    (h : e.V 1 = d.V (i+1)) (k : ℕ) : e.V (k+1) = d.V (k+i+1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have ha := e.V_pair k
    rw [ih] at ha
    rw [show k.succ+i = k+i+1 by omega]
    exact (d.pair_unique hi ha (d.V_pair (k+i))).2

theorem V_reverse {e : Chart (mirror z)} (hi : Function.Injective (mirror z))
    (h : e.V 1 = d.V d.h) (k : ℕ) (hk : k < d.h) : e.V (k+1) = d.V (d.h - k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have ha := e.V_pair k
    rw [ih (by omega),show d.h - k = d.h - k.succ + 1 by omega] at ha
    exact (e.pair_unique hi ha (pair_mirror (d.V_pair (d.h-k.succ)))).2

theorem rotate_word (hz : Optimal z) (hn : 3 ≤ n)
    (hh : d.h = (core (diameterGraph z)).card) (i : ℕ) :
    ∃ e : Chart z, e.h = (core (diameterGraph z)).card ∧
      List.ofFn e.c = (List.ofFn d.c).rotate i := by
  obtain ⟨e,he,heh⟩ := chart_center hz hn (d.V_mem_core (i+1))
  refine ⟨e,heh,List.ext_getElem (by simp [heh,hh]) ?_⟩
  intro k hk hk'
  rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
  apply Nat.add_right_cancel (m := 1)
  rw [e.c_degree hz hn,d.c_degree hz hn]
  simp only [List.length_ofFn,d.V_shift hz.injective i he]
  rw [← d.V_mod ((k+i) % d.h + 1),Nat.mod_add_mod,d.V_mod]

theorem reverse_word (hz : Optimal z) (hn : 3 ≤ n)
    (hh : d.h = (core (diameterGraph z)).card) :
    ∃ e : Chart (mirror z), e.h = (core (diameterGraph (mirror z))).card ∧
      List.ofFn e.c = (List.ofFn d.c).reverse := by
  have hz' := optimal_mirror hz
  have hm : d.V d.h ∈ core (diameterGraph (mirror z)) := by
    rw [graph_mirror]
    exact d.V_mem_core _
  obtain ⟨e,he,heh⟩ := chart_center hz' hn hm
  refine ⟨e,heh,List.ext_getElem (by simp [heh,hh,graph_mirror]) ?_⟩
  intro k hk hk'
  have hkd : k < d.h := by simpa using hk'
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  apply Nat.add_right_cancel (m := 1)
  rw [e.c_degree hz' hn,d.c_degree hz hn,graph_mirror]
  simp only [List.length_ofFn,d.V_reverse hz'.injective he k hkd]
  congr 3
  omega

end Chart

end Erdos1045.Sine
