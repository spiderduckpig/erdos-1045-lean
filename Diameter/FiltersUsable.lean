module

public import Diameter.FiltersPriced
public import Diameter.TailComplete
import Diameter.BuildGroup0291

@[expose] public section

noncomputable section

namespace Erdos1045.Filters.Band

structure Usable (q : Band ℝ) {n : ℕ} [NeZero n] (s : Fin n → Bool) (P : ℝ) : Prop where
  high : P ≤ q.hi
  fourth : ((n:ℝ)*q.x)^2*(q.K*Box.score s+P^2/2) ≤ q.F^2 ∨
    (n:ℝ)^2 * Frozen.fourth (Tail.ratios (Tail.complete n (Box.field s))) ≤ q.F^2
  operator : ∀ i, |Box.T (Box.field s) i| ≤ q.g
  slope : ∀ t : Fin n → ℝ, ∀ S : ℝ, 0 ≤ S →
    Frozen.RMS t (1.031*S/n) → Frozen.RMS (Tail.omegaField t) (q.o*S) →
    (n:ℝ)*Tail.mean (fun i => Sample.potential s i * Tail.omegaField t i) ≤ q.s*S

theorem Effective.usable {q : Band ℝ} {n : ℕ} [NeZero n] {s : Fin n → Bool} {P : ℝ}
    (h : q.Effective s P) : q.Usable s P :=
  ⟨h.high, .inl h.fourth, h.operator, h.slope⟩

end Erdos1045.Filters.Band
