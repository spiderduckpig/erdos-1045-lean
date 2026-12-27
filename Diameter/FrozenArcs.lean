module

public import Diameter.Defs
public import Diameter.FrozenSign
public import Diameter.FrozenMove

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool}

theorem variance_first (hm : 64 ≤ m) {d : ℝ} (hv : Box.HasVariance s d) :
    scaledFirst s ^ 2 ≤ 39.6 * d := by
  obtain ⟨a, b, c, _, _, _, he, hr, hv⟩ := hv
  have hu : runVariance a b c = Box.variance m a b c := by
    unfold runVariance Box.variance
    rw [← he]
    push_cast
    ring
  exact (first_sq hm hr he).trans (mul_le_mul_of_nonneg_left (hu.trans_le hv) (by norm_num))

theorem arc_first (hm : 64 ≤ m) (ht : Box.ArcTest m 27) (hk : Box.FarBound m)
    (hp : 12 < Box.price m (Word.width m)) (hs : Word.Anti s) (hl : Box.loss s ≤ 27) :
    √2 * scaledFirst s ≤ 25 := by
  have hb {u : Fin (2 * m) → Bool} (hu : Box.HasVariance u 6) : scaledFirst u ≤ 15.42 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [variance_first hm hu]
  have h₁ : scaledFirst s ≤ 17.07 := by
    rcases ht.variance27 hk hp hs hl with hv | ⟨t, hst, hv⟩ | ⟨t, u, hst, htu, hv⟩
    · linarith only [hb hv]
    · linarith only [short_move hm hs hst, hb hv]
    · have hu : scaledFirst u ≤ 5.14 := by
        apply le_of_sq_le_sq _ (by norm_num)
        linarith only [variance_first hm hv]
      linarith only [short_move hm hs hst, short_move hm (hst.anti hs) htu, hu]
  have h₂ : √2 ≤ 1.415 := Real.sqrt_le_iff.mpr (by norm_num)
  exact (mul_le_mul h₂ h₁ (by unfold scaledFirst; positivity) (by norm_num)).trans (by norm_num)

/-- The sign model assumptions used in the full-order comparison. -/
structure SignTest (m : ℕ) [NeZero m] : Prop where
  arcs : Box.ArcTest m 27
  far : Box.FarBound m
  price : 12 < Box.price m (Word.width m)
  trial : 0.256 ≤ Box.score (Word.canonical m)

theorem SignTest.best (ht : SignTest m) (s : Fin (2 * m) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical m) :=
  Box.score_le_of_loss (ht.arcs.nonneg (by norm_num) ht.far hs)

theorem SignTest.gap (ht : SignTest m) (hs : Word.Anti s) (hn : ¬Word.Balanced s) :
    11.4 ≤ Box.loss s := by
  have h₁ := ht.arcs.weaken (show (13 : ℝ) ≤ 27 by norm_num)
  linarith only [h₁.separation ht.far (by norm_num) ht.price hs hn]

variable {ι : Type*} [Fintype ι] {a : State}
  {f : Fields (2 * m)} {g : Frame ι} {D τ : ℝ}

theorem sign_of_arcs (ht : SignTest m) (h : FieldData a f) (hc : Center a f g)
    (hg : ChordData a g D τ) (hn : 128 ≤ a.n) (hS : 0 ≤ a.S) (hW : 0 ≤ a.W)
    (hQ : 0 ≤ a.Q) (hp : a.P = √2 * ‖Tail.first f.q‖)
    (hB : a.B = Box.score (Word.canonical m)) (hv : a.V = Box.V f.q)
    (hd : a.d = Box.loss f.word) (hw : Word.Anti f.word)
    (hτ : τ ≤ 0.078) (hcut : sizeSq g.move ≤ 3.5) (hQ' : a.Q ≤ 2.05)
    (hstart : ∀ i, |f.q i| + 1.415 * a.P ≤ 8.3 * kappa a.n) :
    Word.Balanced f.word ∧ a.S < 7 / a.n ∧ a.W < 4 / a.n := by
  have hs : ScoreData a f :=
    ⟨by rw [hB]; exact ht.best, hv, by rw [hd, h.order, hB]; rfl⟩
  have hn' : 128 ≤ 2 * m := by rw [h.order] at hn; exact_mod_cast hn
  apply sign_of_bounds h hc hs hg hn hS hW hQ hp (hB ▸ ht.trial) hw hτ hcut hQ' hstart
  · rw [hd]
    exact fun hl => arc_first (by omega) ht.arcs ht.far ht.price hw hl.le
  · rw [hd]
    exact ht.gap hw

end Erdos1045.Frozen
