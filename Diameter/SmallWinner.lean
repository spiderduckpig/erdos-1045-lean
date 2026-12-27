module

public import Diameter.SmallBound
public import Diameter.RegularRows
public import Diameter.GraphCornerNorm
public import Diameter.StationaryFermat
import Diameter.BuildGroup0393

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Filter
open scoped Topology

variable {d k : ℕ} {z w : Fin (d+1) → ℂ}

namespace Frame

theorem split_zero (f : Frame d k) (i j l : Fin k) :
    (BSpan.splitCost f.angle i j l).real.c = 0 := by
  rw [BSpan.split_real]
  have hr (i : Fin k) : (Span.pay (BSpan.tab f.angle) i).c = 0 := by
    unfold Span.pay
    split
    · rfl
    · change _ * (0:ℝ) + 0 = 0
      ring
  have he (i : Fin k) : (Span.rebate (BSpan.tab f.angle) i).c = 0 := by
    change (Span.pay (BSpan.tab f.angle) i).c - _ * (0:ℝ) = 0
    rw [hr]; ring
  change _ * (Span.rebate (BSpan.tab f.angle) j).c +
    _ * (Span.rebate (BSpan.tab f.angle) l).c + _ * (0:ℝ) -
    (Span.pay (BSpan.tab f.angle) i).c = 0
  rw [hr,he,he]
  ring

theorem added_zero (f : Frame d k) {l : Plan k} (h : l.tight = true) :
    (f.added l.A l.den).real.c = 0 := by
  rw [added,BForm.real_total]
  simp only [Form.total]
  apply sum_eq_zero
  intro i _
  rw [BForm.real_scale]
  have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (l.A.get_mem i)
  unfold bonusForm
  cases he : (l.A.get i).op with
  | transfer _ _ _ =>
    rw [Form.scale]
    simp only [split_zero]
    ring
  | displace _ _ => rw [he] at hi; contradiction

theorem chart_inj (p : Chart z) : Function.Injective z := by
  intro i j he
  have hd := p.point_dist (p.ccw.symm i) (p.ccw.symm j)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,he,sub_self,norm_zero,zero_div] at hd
  exact p.ccw.symm.injective (p.point_injective (sub_eq_zero.mp (norm_eq_zero.mp hd)))

structure Pinned (f : Frame d k) (l : Plan k) (s : Seed w l.c) : Prop where
  ref : ∀ i ≤ d+1, (f.t i).x = s.t i
  free : ∀ i, f.free i = i.val+1
  fit : ∀ t : ℕ → ℝ, t 0 = 0 → t (d+1) = π → f.Fits t (d+1)
  check : f.verified l = true
  tight : l.tight = true

def OpenSeed {c : List ℕ} (s : Seed w c) : Prop :=
  ∀ᶠ t : ℕ → ℝ in 𝓝 s.t, t 0 = 0 → t (d+1) = π →
    (∑ j ∈ range c.length, (-1:ℂ)^j * ray (t ((c.take j).sum))) = 0 →
    ∃ z' : Fin (d+1) → ℂ, ∃ p : Chart z', List.ofFn p.c = c ∧
      (∀ i, i ≤ d+1 → p.t i = t i) ∧ ∀ i, p.slotsFn i = slotValue c t i.val

namespace Pinned

variable {f : Frame d k} {l : Plan k} {s : Seed w l.c} (h : f.Pinned l s)

include h

theorem shift_eq (t : ℕ → ℝ) : f.shift t = s.shift t := by
  funext i
  rw [Frame.shift,Seed.shift,h.free,h.ref _ (by omega)]

theorem supports (p : Chart z) (hc : List.ofFn p.c = l.c) : f.Supports p l.c :=
  ⟨hc,h.fit _ p.t_zero p.t_end,verified_keys h.check,(h.ref _ (by omega)).trans s.t_zero,
    (h.ref _ le_rfl).trans s.t_end⟩

theorem exact_at (p : Chart z) (hc : List.ofFn p.c = l.c)
    (ht : ∀ i, i ≤ d+1 → p.t i = s.t i) :
    (f.budget l).real.c = F s.slotsFn := by
  have hv := h.supports p hc
  have h₀ : f.shift p.t = 0 := by
    rw [h.shift_eq]
    funext i
    simp [Seed.shift,ht _ (show i.val+1 ≤ d+1 by omega)]
  have hr := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h.check).1).1).2
  have he := hv.rows_exact hr (chart_inj p) h₀ (Bool.and_eq_true_iff.mp h.tight).1
  have hp : (f.pivotCost l).real.c = 0 := by
    rw [pivotCost,BForm.real_total]
    simp only [Form.total]
    apply sum_eq_zero
    intro i _
    rw [BForm.real_scale,Form.scale]
    simp only [f.pivot_zero s h.ref (p.word_sum hc),mul_zero]
  rw [budget,basic,BForm.real_add,BForm.real_add]
  change (f.bound l.R l.den).real.c + (f.added l.A l.den).real.c + (f.pivotCost l).real.c = _
  rw [he,f.added_zero h.tight,hp,add_zero,add_zero]
  exact p.F_eq_seed s hc (fun i hi => ht i hi.le)

theorem at_seed (ho : OpenSeed s) :
    (f.budget l).real.c = F s.slotsFn := by
  obtain ⟨_,p,hc,ht,_⟩ := ho.self_of_nhds s.t_zero s.t_end s.closure
  exact h.exact_at p hc ht

theorem near (ho : OpenSeed s) :
    ∀ᶠ t : ℕ → ℝ in 𝓝 s.t, t 0 = 0 → t (d+1) = π →
      (∑ j ∈ range l.c.length, (-1:ℂ)^j * ray (t ((l.c.take j).sum))) = 0 →
      F (fun i : Fin (d+1) => slotValue l.c t i.val) ≤
        Form.val (s.shift t) (Span.remainder (BSpan.tab f.angle) (s.shift t)) (f.budget l).real := by
  filter_upwards [ho] with t hnear h₀ hn hc
  obtain ⟨_,p,hw,ht,hp⟩ := hnear h₀ hn hc
  have hs := h.supports p hw
  have hu := f.major l p hw (chart_inj p) hs.fits hs.start hs.finish h.check
  have he : s.shift p.t = s.shift t := by
    funext i
    rw [Seed.shift,Seed.shift,ht _ (by omega)]
  rw [eval,h.shift_eq,he,funext hp] at hu
  exact hu

end Pinned

end Frame
end Erdos1045.Sine
