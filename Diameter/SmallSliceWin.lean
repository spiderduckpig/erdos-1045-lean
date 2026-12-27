module

public import Diameter.GraphSlice

public import Diameter.GraphQDirectBudget
public import Diameter.GraphQWin

/-!
# Rigidity at a stationary reference from certified sums of terms
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Frame.QPinned

open Real Finset SecantMatrix
open scoped Topology

variable {d k : ℕ} {z w : Fin (d+1) → ℂ} {f : Frame d k} {l : QPlan k} {s : Seed w l.c}

/-- Strict maximization from a sparse packed lower triangular matrix certificate. -/
theorem rigidity_slice (h : f.QPinned l s) {witness : Slice.Spec}
    (hslice : Slice.Covers (f.qDirectBudget l) witness) (p : Chart z) (hc : List.ofFn p.c = l.c)
    (ho : OpenSeed s) (hi : Function.Injective w) (hz : Optimal z) (hw : Feasible w)
    (hcontact : ∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 ↔ Contact l.c i.val j.val = true)
    (hstat : ∀ v : Fin (d+1) → ℂ, (∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 →
      ((v i-v j) / (s.slotsFn i-s.slotsFn j)).re = 0) →
      (∑ i, ∑ j ∈ Iio i, ((v i-v j)/(s.slotsFn i-s.slotsFn j)).re) = 0)
    (i j : Fin d)
    (hdet : 1/10 ≤ |planeDet (cornerVector l.c s.t i) (cornerVector l.c s.t j)|)
    (hi' : ‖cornerVector l.c s.t i‖ = 1) (hj' : ‖cornerVector l.c s.t j‖ = 1)
    (hleft : (hslice.form.g i).abs.hi (1/100000) = true)
    (hright : (hslice.form.g j).abs.hi (1/100000) = true)
    {τ : Type*} [Fintype τ] {Z : Fin d → τ → ℤ} {b t : ℕ}
    (hmat : hslice.form.winning_lower (correction d k (1/10000)) Z b t = true) :
    ∀ a, a < d+1 → p.t a = s.t a := by
  have hs := h.supports p hc
  have hv := hs.valid
  have hpos : ∀ i ∈ l.c, 0 < i := by
    rw [← hc]
    intro i hmem
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hmem
    exact p.c_pos a
  have hmin : 3 ≤ l.c.length := by rw [p.word_length hc]; exact p.h_min
  have ha := h.at_seed ho
  have hg := s.tangent_grad hmin (p.word_sum hc) hpos hi hcontact hstat
    (BSpan.tab f.angle) (fun i => half_pi_mem (hv i).1) (f.qBudget l).real ha (h.near ho)
  have hgi : |(f.qBudget l).real.g i| ≤ 1/100000 := by
    rw [← f.qDirectBudget_real l, ← hslice.form_real]
    simpa only [BForm.real,Box.abs_x,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using Box.hi_sound hleft
  have hgj : |(f.qBudget l).real.g j| ≤ 1/100000 := by
    rw [← f.qDirectBudget_real l, ← hslice.form_real]
    simpa only [BForm.real,Box.abs_x,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using Box.hi_sound hright
  have hb := p.corner_linear s hc (f.qBudget l).real.g i j (by norm_num : (0:ℝ) < 1/10)
    hdet hgi hgj hi' hj' hg
  have he : f.shift p.t = p.cornerShift s := h.shift_eq p.t
  have hlin : dot (f.qBudget l).real.g (f.shift p.t) ≤
      quad (correction d k (1/10000)).real.m (f.shift p.t) := by
    rw [he,correction_eq]
    norm_num
    apply (le_abs_self _).trans
    convert hb using 1
    ring
  have hF := (p.represents.compare s.represents hz hw hi).trans
    (f.qMajor l p hc hz.injective hs.fits hs.start hs.finish h.check)
  have hF' : (f.qBudget l).real.c ≤ f.eval p.t (f.qBudget l) := ha.trans_le hF
  rw [← f.qDirectBudget_real l, ← hslice.form_real] at hlin
  rw [eval,← f.qDirectBudget_real l, ← hslice.form_real] at hF'
  have hx := BForm.winning_lower_sound hmat (f.shift p.t) _ (Span.remainder_nonneg _ _ hv) hlin hF'
  rw [he] at hx
  intro a h₀
  cases a with
  | zero => rw [p.t_zero,s.t_zero]
  | succ a =>
    have hh := congrFun hx (⟨a,by omega⟩ : Fin d)
    exact sub_eq_zero.mp hh

end Erdos1045.Sine.Frame.QPinned
