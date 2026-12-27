module

public import Diameter.Defs
public import Diameter.FrozenStart
public import Diameter.FrozenTable
import Diameter.BuildAfterFrozenAngularProof

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

variable {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] {a : State}
  {f : Fields (2 * m)} {g : Frame ι} {D τ : ℝ}

theorem FieldData.inputs (h : FieldData a f) (ha : Spectral a)
    (hc : Center a f g) (hs : ScoreData a f) (hg : ChordData a g D τ)
    (hp : a.P = √2 * ‖Tail.first f.q‖) (hQ : a.Q ≤ 2.05)
    (hstart : ∀ i, |f.q i| + 1.415 * a.P ≤ 8.3 * kappa a.n)
    (hnear : a.d < 27 → √2 * scaledFirst f.word ≤ 25) : Inputs a where
  order := ha.order
  angle₀ := ha.angle₀
  free₀ := ha.free₀
  radial₀ := ha.radial₀
  loss₀ := ha.loss₀
  trial := ha.best
  spectral := ha.spectral
  amplitude _ hr hb := h.q_bound ha hr hb hQ
  log _ hr hb := hg.log_bound ha hr hb (h.q_bound ha hr hb hQ) (hc.row_bound h ha hr hb hstart)
  support _ hr hb := h.compare ha hs hr hb (h.q_bound ha hr hb hQ)
  discrepancy _ hr hb := h.discrepancy ha hp hnear hr hb (h.q_bound ha hr hb hQ)

/-- The sign conclusion from field identities, the chord bounds and two word estimates. -/
theorem sign_of_bounds (h : FieldData a f) (hc : Center a f g)
    (hs : ScoreData a f) (hg : ChordData a g D τ)
    (hn : 128 ≤ a.n) (hS : 0 ≤ a.S) (hW : 0 ≤ a.W) (hQ : 0 ≤ a.Q)
    (hp : a.P = √2 * ‖Tail.first f.q‖) (hB : 0.256 ≤ a.B) (hw : Word.Anti f.word)
    (hτ : τ ≤ 0.078) (hcut : sizeSq g.move ≤ 3.5) (hQ' : a.Q ≤ 2.05)
    (hstart : ∀ i, |f.q i| + 1.415 * a.P ≤ 8.3 * kappa a.n)
    (hnear : a.d < 27 → √2 * scaledFirst f.word ≤ 25)
    (hgap : ¬Word.Balanced f.word → 11.4 ≤ a.d) :
    Word.Balanced f.word ∧ a.S < 7 / a.n ∧ a.W < 4 / a.n := by
  have ha := h.spectral hs hn hS hW hQ hp hB hw
  obtain ⟨hu, hv⟩ := hg.start ha hτ hcut hQ'
  exact balanced (h.inputs ha hc hs hg hp hQ' hstart hnear) hu hv
    (ha.first_le.trans hQ') ha.value₀ hgap

end Erdos1045.Frozen
