module

public import Diameter.Defs
public import Diameter.FrozenRoot
public import Diameter.AlgebraLarge
import Diameter.BuildAfterGraphConstants

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

variable {m : ℕ} [NeZero m]

theorem root_large (hn : 128 ≤ 2*m) :
    ∃ p : Parameters m, equations m p ∧ Optimal (evaluated (Word.canonical m) p.1 p.2) := by
  obtain ⟨x, hx, hr⟩ := Word.canonical_optimal_large hn
  obtain ⟨θ, v, h, hdist⟩ := chart_root hn hx hr (chart_large hn hr.order hx hr.gauge)
  exact ⟨(θ, v), h, hdist.optimal hx⟩

theorem equations_unique (hn : 128 ≤ 2*m) {p q : Parameters m}
    (hp : equations m p) (hq : equations m q) : p = q := by
  obtain ⟨ht, hv⟩ := Critical.unique hp hq hn (Word.anti_canonical m)
  exact Prod.ext ht hv

/-- Exactly one zero of the directional equations in the indicated chart. -/
theorem unique_root (hn : 128 ≤ 2*m) : ∃! p : Parameters m, equations m p := by
  obtain ⟨p, hp, _⟩ := root_large hn
  exact ⟨p, hp, fun _ hq => equations_unique hn hq hp⟩

/-- The equations alone specify the extremal distances, without any comparison
against competing configurations in their definition. -/
theorem root_optimal (hn : 128 ≤ 2*m) {p : Parameters m} (hp : equations m p) :
    Optimal (evaluated (Word.canonical m) p.1 p.2) := by
  obtain ⟨q, hq, ho⟩ := root_large hn
  rwa [equations_unique hn hp hq]

theorem value_large (hn : 128 ≤ 2*m) : M (2*m) = chartValue m := by
  classical
  have h := (unique_root hn).exists
  rw [chartValue, dite_eq_left h]
  exact (root_optimal hn (Classical.choose_spec h)).2.symm

end Erdos1045.Frozen
