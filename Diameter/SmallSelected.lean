module

public import Diameter.SmallShort
public import Diameter.SmallConclusion

@[expose] public section

namespace Erdos1045.Small

open Sine

variable {n : ℕ} [NeZero n]

/-- Reduce the global result to the words allowed by an additional necessary condition. -/
theorem matched_of_selection {w : Fin n → ℂ} {L : List (List ℕ)} (hn : 3 ≤ n)
    (sel : ∀ {z : Fin n → ℂ}, (p : Chart z) → List.ofFn p.c ∈ words n →
       Optimal z → List.ofFn p.c ∈ L)
    (resolved : ∀ c ∈ L, Resolved w c)
    {z : Fin n → ℂ} (hz : Optimal z) : Matches z w := by
  refine all_matched hn ?_ hz
  intro c hc v p hp hv
  subst c
  exact resolved _ (sel p hc hv) p rfl hv

end Erdos1045.Small
