module

public import Diameter.GraphQExact

/-!
# Strict maximization when smooth chord estimates are used
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Frame

open Real Finset Filter SecantMatrix
open scoped Topology

variable {d k : ℕ} {z w : Fin (d+1) → ℂ}

theorem qVerified_keys {f : Frame d k} {l : QPlan k} (h : f.qVerified l = true) :
    f.frameOK l.c = true := by
  simp only [qVerified,Bool.and_eq_true] at h
  exact h.1.1.1

structure QPinned (f : Frame d k) (l : QPlan k) (s : Seed w l.c) : Prop where
  ref : ∀ i ≤ d+1, (f.t i).x = s.t i
  free : ∀ i, f.free i = i.val+1
  fit : ∀ t : ℕ → ℝ, t 0 = 0 → t (d+1) = π → f.Fits t (d+1)
  check : f.qVerified l = true
  tight : l.tight = true

namespace QPinned

variable {f : Frame d k} {l : QPlan k} {s : Seed w l.c} (h : f.QPinned l s)

include h

theorem shift_eq (t : ℕ → ℝ) : f.shift t = s.shift t := by
  funext i
  rw [Frame.shift,Seed.shift,h.free,h.ref _ (by omega)]

theorem supports (p : Chart z) (hc : List.ofFn p.c = l.c) : f.Supports p l.c :=
  ⟨hc,h.fit _ p.t_zero p.t_end,qVerified_keys h.check,(h.ref _ (by omega)).trans s.t_zero,
    (h.ref _ le_rfl).trans s.t_end⟩

theorem exact_at (p : Chart z) (hc : List.ofFn p.c = l.c)
    (ht : ∀ i, i ≤ d+1 → p.t i = s.t i) :
    (f.qBudget l).real.c = F s.slotsFn := by
  have hv := h.supports p hc
  have h₀ : f.shift p.t = 0 := by
    rw [h.shift_eq]
    funext i
    simp [Seed.shift,ht _ (show i.val+1 ≤ d+1 by omega)]
  have hr := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h.check).1).1).2
  have he := hv.qRowsExact hr (chart_inj p) h₀ (Bool.and_eq_true_iff.mp h.tight).1
  have hp : (f.pivotCost l.base).real.c = 0 := by
    rw [pivotCost,BForm.real_total]
    simp only [QPlan.base,Form.total]
    apply sum_eq_zero
    intro i _
    rw [BForm.real_scale,Form.scale]
    simp only [f.pivot_zero s h.ref (p.word_sum hc),mul_zero]
  rw [qBudget,BForm.real_add,BForm.real_add]
  change (f.qBound l.c l.R l.den).real.c + (f.added l.base.A l.base.den).real.c + (f.pivotCost l.base).real.c = _
  rw [he,f.added_zero (l := l.base) (Bool.and_eq_true_iff.mp h.tight).2,hp,add_zero,add_zero]
  exact p.F_eq_seed s hc (fun i hi => ht i hi.le)

theorem at_seed (ho : OpenSeed s) :
    (f.qBudget l).real.c = F s.slotsFn := by
  obtain ⟨_,p,hc,ht,_⟩ := ho.self_of_nhds s.t_zero s.t_end s.closure
  exact h.exact_at p hc ht

theorem near (ho : OpenSeed s) :
    ∀ᶠ t : ℕ → ℝ in 𝓝 s.t, t 0 = 0 → t (d+1) = π →
      (∑ j ∈ range l.c.length, (-1:ℂ)^j * ray (t ((l.c.take j).sum))) = 0 →
      F (fun i : Fin (d+1) => slotValue l.c t i.val) ≤
        Form.val (s.shift t) (Span.remainder (BSpan.tab f.angle) (s.shift t)) (f.qBudget l).real := by
  filter_upwards [ho] with t hnear h₀ hn hc
  obtain ⟨_,p,hw,ht,hp⟩ := hnear h₀ hn hc
  have hs := h.supports p hw
  have hu := f.qMajor l p hw (chart_inj p) hs.fits hs.start hs.finish h.check
  have he : s.shift p.t = s.shift t := by
    funext i
    rw [Seed.shift,Seed.shift,ht _ (by omega)]
  rw [eval,h.shift_eq,he,funext hp] at hu
  exact hu

end QPinned

namespace QPinned

variable {d k : ℕ} {z w : Fin (d+1) → ℂ} {f : Frame d k} {l : QPlan k} {s : Seed w l.c}

/-- Strict maximization from a lower triangular matrix certificate. -/
theorem rigidity_lower (h : f.QPinned l s) (p : Chart z) (hc : List.ofFn p.c = l.c)
    (ho : OpenSeed s) (hi : Function.Injective w) (hz : Optimal z) (hw : Feasible w)
    (hcontact : ∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 ↔ Contact l.c i.val j.val = true)
    (hstat : ∀ v : Fin (d+1) → ℂ, (∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 →
      ((v i-v j) / (s.slotsFn i-s.slotsFn j)).re = 0) →
      (∑ i, ∑ j ∈ Iio i, ((v i-v j)/(s.slotsFn i-s.slotsFn j)).re) = 0)
    (i j : Fin d)
    (hdet : 1/10 ≤ |planeDet (cornerVector l.c s.t i) (cornerVector l.c s.t j)|)
    (hi' : ‖cornerVector l.c s.t i‖ = 1) (hj' : ‖cornerVector l.c s.t j‖ = 1)
    (hleft : ((f.qBudget l).g i).abs.hi (1/100000) = true)
    (hright : ((f.qBudget l).g j).abs.hi (1/100000) = true)
    {τ : Type*} [Fintype τ] {Z : Fin d → τ → ℤ} {b t : ℕ}
    (hmat : (f.qBudget l).winning_lower (correction d k (1/10000)) Z b t = true) :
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
    simpa only [BForm.real,Box.abs_x,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using Box.hi_sound hleft
  have hgj : |(f.qBudget l).real.g j| ≤ 1/100000 := by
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
  have hx := BForm.winning_lower_sound hmat (f.shift p.t) _ (Span.remainder_nonneg _ _ hv) hlin hF'
  rw [he] at hx
  intro a h₀
  cases a with
  | zero => rw [p.t_zero,s.t_zero]
  | succ a =>
    have hh := congrFun hx (⟨a,by omega⟩ : Fin d)
    exact sub_eq_zero.mp hh

end QPinned

end Erdos1045.Sine.Frame
