module

public import Diameter.GraphPrefix
public import Diameter.SmallScore
public import Diameter.StationarySine
import Diameter.BuildAfterConeLower

/-!
# Recovering an optimizer from its block word and angles
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Fin.NatCast

variable {n : ℕ} [NeZero n] {z w : Fin n → ℂ} {c : List ℕ}

namespace Seed

variable (s : Seed w c)

def slotsFn (i : Fin n) : ℂ :=
  ((if s.reflect then (starRingEnd ℂ) (w (s.σ i)) else w (s.σ i)) - s.origin) / s.scale

theorem represents : Represents w s.slotsFn := by
  refine ⟨s.σ,fun i j => ?_⟩
  rw [slotsFn,slotsFn,← sub_div,sub_sub_sub_cancel_right,norm_div,s.scale_norm]
  split <;> simp [← map_sub]

theorem slot_eq (i : Fin n) {j : ℕ} (hj : j < c.length)
    (hl : (c.take j).sum ≤ i.val) (hu : i.val < (c.take (j+1)).sum) :
    s.slotsFn i = s.P (j+1) - (-1:ℂ)^j * ray (s.t i.val) := by
  simpa only [slotsFn,Fin.cast_val_eq_self] using s.slots j i.val hj hl hu

end Seed

namespace Chart

variable (d : Chart z) (s : Seed w c)

def toSeed : Seed z (List.ofFn d.c) where
  t := d.t
  P := d.P
  σ := d.σ
  scale := d.scale
  origin := d.origin
  reflect := false
  scale_norm := d.scale_norm
  t_zero := d.t_zero
  t_step := d.t_step
  t_period := d.t_period
  P_zero := d.P_zero
  P_end := by rw [List.length_ofFn,d.P_end]
  P_step := by
    intro j hj
    rw [List.length_ofFn] at hj
    rw [← d.J_eq_take_sum _ hj.le]
    exact d.P_step j hj
  slots := by
    intro j k hj hl hu
    rw [List.length_ofFn] at hj
    rw [← d.J_eq_take_sum _ hj.le] at hl
    rw [← d.J_eq_take_sum _ hj] at hu
    exact d.slots j k hj hl hu

theorem P_eq_seed (hc : List.ofFn d.c = c) (ht : ∀ k, k < n → d.t k = s.t k)
    (j : ℕ) (hj : j ≤ d.h) : d.P j = s.P j := by
  induction j with
  | zero => rw [d.P_zero,s.P_zero]
  | succ j ih =>
    have h : j < d.h := hj
    rw [d.P_step _ h,s.P_step j (by rw [d.word_length hc]; exact h),
      ← d.J_eq_take_of_word hc j h.le,ht _ (d.J_lt_n h),ih h.le]
    rfl

theorem slotsFn_eq_seed (hc : List.ofFn d.c = c) (ht : ∀ k, k < n → d.t k = s.t k) :
    d.slotsFn = s.slotsFn := by
  funext i
  obtain ⟨j,⟨hj,hl,hu⟩,_⟩ := d.locate i.val i.isLt
  have hl' := hl
  have hu' := hu
  rw [d.J_eq_take_of_word hc j hj.le] at hl'
  rw [d.J_eq_take_of_word hc _ hj] at hu'
  rw [slotsFn,d.site_eq j _ hj hl hu,s.slot_eq i (by rw [d.word_length hc]; exact hj) hl' hu',
    d.P_eq_seed s hc ht (j+1) hj,u,ht _ i.isLt]
  rfl

theorem F_eq_seed (hc : List.ofFn d.c = c) (ht : ∀ k, k < n → d.t k = s.t k) :
    F d.slotsFn = F s.slotsFn := by rw [d.slotsFn_eq_seed s hc ht]

theorem Δ_eq_seed (hc : List.ofFn d.c = c) (ht : ∀ k, k < n → d.t k = s.t k) :
    Δ z = Δ w := by rw [d.represents.product,s.represents.product,d.slotsFn_eq_seed s hc ht]

theorem congruent_seed (hc : List.ofFn d.c = c) (ht : ∀ k, k < n → d.t k = s.t k) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i j, ‖z i - z j‖ = ‖w (τ i) - w (τ j)‖ := by
  obtain ⟨σ,hσ⟩ := d.represents
  obtain ⟨ρ,hρ⟩ := s.represents
  refine ⟨σ.symm.trans ρ,fun i j => ?_⟩
  have h := hσ (σ.symm i) (σ.symm j)
  rw [d.slotsFn_eq_seed s hc ht,hρ,σ.apply_symm_apply,σ.apply_symm_apply] at h
  exact ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp h).symm

end Chart

end Erdos1045.Sine
