module

public import Diameter.Defs
public import Diameter.FrozenTransfer
public import Diameter.TailChord

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real

variable {ι : Type*} [Fintype ι] {a : State} {g : Frame ι} {D τ : ℝ}

def Frame.move (g : Frame ι) (i : ι) := g.X i + (g.Z i + g.U i)
def Frame.center (g : Frame ι) (i : ι) := g.X i + g.U i

theorem Frame.move_sq (g : Frame ι) : sizeSq g.move = sizeSq g.Z + sizeSq g.center := by
  let f := fun i => ‖g.move i‖ ^ 2
  have hh (i : ι) : f i + f (g.flip i) = 2 * (‖g.Z i‖ ^ 2 + ‖g.center i‖ ^ 2) := by
    simp only [f, move, center, g.forced, g.angle, g.free, sq_norm, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im]
    ring
  have he := sum_congr (s₂ := univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib, Equiv.sum_comp g.flip f, ← mul_sum, sum_add_distrib, ← two_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he

theorem Frame.free_sq_le (g : Frame ι) : sizeSq g.U ≤ 2 * sizeSq g.center + 2 * sizeSq g.X := by
  unfold sizeSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h₁ : ‖g.U i‖ ≤ ‖g.center i‖ + ‖g.X i‖ := by
    simpa only [center, add_sub_cancel_left] using norm_sub_le (g.center i) (g.X i)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, sq_nonneg (‖g.center i‖ - ‖g.X i‖)]

theorem ChordData.start (hg : ChordData a g D τ) (ha : Spectral a)
    (hτ : τ ≤ 0.078) (hcut : sizeSq g.move ≤ 3.5) (hQ : a.Q ≤ 2.05) :
    a.S ≤ 2.3 ∧ a.W ≤ 3.5 := by
  rw [Frame.move_sq] at hcut
  have hz : 0 ≤ sizeSq g.Z := by unfold sizeSq; positivity
  have hc : 0 ≤ sizeSq g.center := by unfold sizeSq; positivity
  have h₁ := real_lower ha.angle₀ hg.deficit₀ hg.deficit hg.angle₀ hτ
    (show 0 ≤ realSq g.Z by unfold realSq; positivity) hg.real
  have h₂ : sizeSq g.X ≤ a.Q ^ 2 / 2 := by
    linarith only [hg.mass, ha.spectral, ha.value₀]
  have h₃ := g.free_sq_le
  rw [sizeSq_eq g.U, hg.free] at h₃
  rw [sizeSq_eq g.Z] at hcut
  have h₄ : 0 ≤ imagSq g.Z := by unfold imagSq; positivity
  have h₅ : 0 ≤ imagSq g.U := by unfold imagSq; positivity
  constructor <;> apply le_of_sq_le_sq _ (by norm_num)
  · linarith only [hcut, hc, h₁, hg.deficit, h₄]
  · rw [sizeSq_eq g.Z] at hz
    linarith only [hcut, hz, h₂, h₃, h₅, pow_le_pow_left₀ ha.radial₀ hQ 2]

variable {n : ℕ} [NeZero n] {f : Fields n}

/-- Identification of the forced chords and their two real edge coordinates. -/
structure Center (a : State) (f : Fields n) (g : Frame ι) where
  z : ZMod n → ℂ
  re : ∀ i, |Tail.edgeReal z i| ≤ √2 * a.P
  im : ∀ i, Tail.edgeImag z i = -Tail.grid f.q i
  chord : ∀ i, ∃ j k, g.X i = Erdos1045.Spectral.chord z j k

omit [Fintype ι] in
theorem Center.bound (hc : Center a f g) (h : FieldData a f) (ha : Spectral a)
    {C : ℝ} (hq : ∀ i, |f.q i| + 1.415 * a.P ≤ C) (i : ι) : ‖g.X i‖ ≤ C / a.n := by
  obtain ⟨j, k, he⟩ := hc.chord i
  have hp : √2 * a.P ≤ 1.415 * a.P :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) ha.first₀
  have hb (l : ZMod n) : |Tail.edgeImag hc.z l| ≤ C - 1.415 * a.P := by
    rw [hc.im, abs_neg]
    exact le_sub_iff_add_le.mpr (hq _)
  have hn := h.order_ge ha
  have hu := Tail.center_peak_of_edges (by omega : 1 < n) ha.first₀
    ((abs_nonneg _).trans (hb 0)) hc.re hb j k
  rw [he, le_div_iff₀ ha.pos, h.order]
  linarith only [hu, hp]

omit [Fintype ι] in
theorem Center.row_bound (hc : Center a f g) (h : FieldData a f) (ha : Spectral a)
    {r : Row} (hr : r.Valid) (hb : Ready a r)
    (hstart : ∀ i, |f.q i| + 1.415 * a.P ≤ 8.3 * kappa a.n) (i : ι) :
    ‖g.X i‖ ≤ r.X / r.scale a.n := by
  cases hi : r.initial with
  | false =>
    simp only [Row.scale, hi, Bool.false_eq_true, ite_false]
    exact hc.bound h ha (h.q_peak ha hr hb hi) i
  | true =>
    apply (hc.bound h ha hstart i).trans
    rw [div_le_div_iff₀ ha.pos (ha.scale_pos r)]
    simp only [Row.scale, hi, ite_true]
    linarith only [mul_le_mul_of_nonneg_right (hr.start hi).2.1 ha.pos.le, kappa_order ha.order]

end Erdos1045.Frozen
