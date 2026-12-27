module

public import Diameter.GraphCanonical
public import Diameter.GraphWordTable
public import Diameter.GraphSeed
public import Diameter.SmallLower
import Diameter.BuildAfterMatrixLoser26Proof

@[expose] public section

noncomputable section

namespace Erdos1045.Small

open Sine Real

variable {n : ℕ} [NeZero n] {z w : Fin n → ℂ} {c : List ℕ}

/-- Equality of the value and the full distance matrix, up to relabeling. -/
def Matches (z w : Fin n → ℂ) : Prop :=
  Δ z = Δ w ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j, ‖z i-z j‖ = ‖w (σ i)-w (σ j)‖

def Resolved (w : Fin n → ℂ) (c : List ℕ) : Prop :=
  ∀ {z : Fin n → ℂ}, (p : Chart z) → List.ofFn p.c = c → Optimal z → Matches z w

theorem resolved_seed (s : Seed w c)
    (h : ∀ {z : Fin n → ℂ}, (p : Chart z) → List.ofFn p.c = c → Optimal z →
       ∀ i, i < n → p.t i = s.t i) : Resolved w c := by
  intro z p hc hz
  exact ⟨p.Δ_eq_seed s hc (h p hc hz),p.congruent_seed s hc (h p hc hz)⟩

theorem resolved_below {μ : ℚ}
    (h : ∀ {z : Fin n → ℂ}, (p : Chart z) → List.ofFn p.c = c → Function.Injective z →
      F p.slotsFn < level n μ)
    (hl : ∀ {z : Fin n → ℂ}, Optimal z → (μ:ℝ) < log (Δ z / (n:ℝ)^n)) :
    Resolved w c := by
  intro z p hc hz
  exact False.elim ((h p hc hz.injective).asymm (p.represents.min_score hz.injective (hl hz)))

theorem all_matched (hn : 3 ≤ n) (h : ∀ c ∈ words n, Resolved w c)
    (hz : Optimal z) : Matches z w := by
  obtain ⟨v,hv,ho,p,_,hc⟩ := exists_canonical_mirror hz hn
  obtain ⟨he,σ,hσ⟩ := h _ hc p rfl ho
  refine ⟨hz.2.trans (ho.2.symm.trans he),σ,fun i j => ?_⟩
  rcases hv with rfl | hmir
  · exact hσ i j
  rw [hmir] at hσ
  simpa only [mirror_dist] using hσ i j

omit [NeZero n] in
theorem optimal_of_matched (hw : Feasible w)
    (h : ∀ {z : Fin n → ℂ}, Optimal z → Matches z w) : Optimal w := by
  obtain ⟨z,hz⟩ := exists_optimal n
  exact ⟨hw,(h hz).1.symm.trans hz.2⟩

end Erdos1045.Small
