module

public import Diameter.GraphReconstruct

/-!
# Closed perturbations of a reference preserve its chart
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real Filter Topology Fin.NatCast

variable {n : ℕ} [NeZero n] {z w : Fin n → ℂ} {c : List ℕ}

theorem continuous_slotValue (c : List ℕ) (i : ℕ) :
    Continuous (fun t => slotValue c t i) := by
  simp only [slotValue,vertexValue,ray]
  fun_prop

namespace Seed

variable (s : Seed w c)

theorem continuous_pointsAt (i : Fin n) : Continuous (fun t => s.pointsAt t i) :=
  ((continuous_slotValue c _).mul continuous_const).add continuous_const

theorem boundary_near (hs : c.sum = n) (hd : s.reflect = false) (hb : BoundaryOrder w) :
    ∀ᶠ t in 𝓝 s.t, BoundaryOrder (s.pointsAt t) := by
  change ∀ᶠ t in 𝓝 s.t, ∀ i j k : Fin n, i < j → j < k →
    0 < orient (s.pointsAt t i) (s.pointsAt t j) (s.pointsAt t k)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => ?_
  by_cases h : i < j ∧ j < k
  · have ht : Continuous (fun t => orient (s.pointsAt t i) (s.pointsAt t j) (s.pointsAt t k)) := by
      have hi := s.continuous_pointsAt i
      have hj := s.continuous_pointsAt j
      have hk := s.continuous_pointsAt k
      exact ((Complex.continuous_re.comp (hj.sub hi)).mul
        (Complex.continuous_im.comp (hk.sub hi))).sub
        ((Complex.continuous_im.comp (hj.sub hi)).mul
          (Complex.continuous_re.comp (hk.sub hi)))
    have hp : 0 < orient (s.pointsAt s.t i) (s.pointsAt s.t j) (s.pointsAt s.t k) := by
      rw [s.pointsAt_self hs hd]
      exact hb h.1 h.2
    exact ((ht.tendsto s.t).eventually (eventually_gt_nhds hp)).mono fun _ he _ _ => he
  exact Eventually.of_forall fun _ hij hjk => (h ⟨hij,hjk⟩).elim

theorem step_near : ∀ᶠ t in 𝓝 s.t, ∀ k, k < n → t k < t (k+1) := by
  have h : ∀ᶠ t in 𝓝 s.t, ∀ k ∈ range n, t k < t (k+1) := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    exact (continuous_apply k).continuousAt.eventually_lt
      (continuous_apply (k+1)).continuousAt (s.t_step k (mem_range.mp hk))
  simpa only [mem_range] using h

theorem slack_near (hs : c.sum = n)
    (hl : ∀ i j : Fin n, Contact c i.val j.val = false → ‖s.slotsFn i - s.slotsFn j‖ < 1) :
    ∀ᶠ t in 𝓝 s.t, ∀ i j : Fin n, Contact c i.val j.val = false →
      ‖slotValue c t i.val - slotValue c t j.val‖ < 1 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : Contact c i.val j.val = false
  · have h₁ := hl i j h
    rw [s.slotsFn_eq_slotValue hs i,s.slotsFn_eq_slotValue hs j] at h₁
    have ht := ((continuous_slotValue c i.val).sub (continuous_slotValue c j.val)).norm
    exact ((ht.tendsto s.t).eventually (eventually_lt_nhds h₁)).mono fun _ he _ => he
  exact Eventually.of_forall fun _ he => (h he).elim

end Seed

namespace Chart

variable (d : Chart z) (s : Seed w c)

theorem nearby_slots (hc : List.ofFn d.c = c) (hd : s.reflect = false) (hb : BoundaryOrder w)
    (ho : SeedOrder c s.σ)
    (hl : ∀ i j : Fin n, Contact c i.val j.val = false → ‖s.slotsFn i - s.slotsFn j‖ < 1) :
    ∀ᶠ t : ℕ → ℝ in 𝓝 s.t, t 0 = 0 → t n = π →
      (∑ j ∈ range c.length, (-1:ℂ)^j * ray (t ((c.take j).sum))) = 0 →
      ∃ w' : Fin n → ℂ, ∃ d' : Chart w', List.ofFn d'.c = c ∧
        (∀ k, k ≤ n → d'.t k = t k) ∧ ∀ i : Fin n, d'.slotsFn i = slotValue c t i.val := by
  have hs := d.word_sum hc
  filter_upwards [s.boundary_near hs hd hb,s.step_near,s.slack_near hs hl]
    with t hbt ht hlt
  intro h₀ hπ hclose
  let e := d.reconstruct s hc ho (t := t) hclose hlt hbt h₀ hπ ht
  refine ⟨s.pointsAt t,e,hc,fun _ hk => liftAngles_eq h₀ hπ hk,?_⟩
  intro i
  change (s.pointsAt t (s.σ (i.val : Fin n)) - s.origin) / s.scale = _
  rw [Fin.cast_val_eq_self,s.pointsAt_slot,add_sub_cancel_right,mul_div_cancel_right₀ _ s.scale_ne]

theorem nearby (hc : List.ofFn d.c = c) (hd : s.reflect = false) (hb : BoundaryOrder w)
    (ho : SeedOrder c s.σ)
    (hl : ∀ i j : Fin n, Contact c i.val j.val = false → ‖s.slotsFn i - s.slotsFn j‖ < 1) :
    ∀ᶠ t : ℕ → ℝ in 𝓝 s.t, t 0 = 0 → t n = π →
      (∑ j ∈ range c.length, (-1:ℂ)^j * ray (t ((c.take j).sum))) = 0 →
      ∃ w' : Fin n → ℂ, ∃ d' : Chart w', List.ofFn d'.c = c ∧ ∀ k, k ≤ n → d'.t k = t k := by
  filter_upwards [d.nearby_slots s hc hd hb ho hl] with t ht
  intro h₀ hπ hclose
  obtain ⟨w',d',hc',ht',_⟩ := ht h₀ hπ hclose
  exact ⟨w',d',hc',ht'⟩

end Chart

end Erdos1045.Sine
