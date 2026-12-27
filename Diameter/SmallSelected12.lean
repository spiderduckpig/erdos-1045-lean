module

public import Diameter.SmallSelected
public import Diameter.StationarySine12

@[expose] public section

namespace Erdos1045.Small

open Sine Stationary Stationary.Order12

structure Selected12 : Prop where
  r81 : ∀ {z : Fin 12 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,2,2,2,2] →
    Function.Injective z → F p.slotsFn < level 12 ((25473/100000:ℚ):ℝ)
  r91 : ∀ {z : Fin 12 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,2,2,2] →
    Function.Injective z → F p.slotsFn < level 12 ((25473/100000:ℚ):ℝ)
  r95 : ∀ {z : Fin 12 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,2,1,1,2,2] →
    Function.Injective z → F p.slotsFn < level 12 ((25473/100000:ℚ):ℝ)
  r99 : ∀ {z : Fin 12 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,1,1,2,1,1,2] →
    Optimal z → ∀ i, i < 12 → p.t i = seed.t i
  r100 : ∀ {z : Fin 12 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,1,1,1,1,2] →
    Function.Injective z → F p.slotsFn < level 12 ((25473/100000:ℚ):ℝ)

namespace Selected12

theorem below {z : Fin 12 → ℂ} (hz : Optimal z) :
    ((25473/100000:ℚ):ℝ) < Real.log (Δ z / (12:ℝ)^12) := by
  apply lt_trans _ (log_lower_12 hz)
  norm_num

theorem resolved (h : Selected12) : ∀ c ∈ short12, Resolved (points root) c := by
  intro c hc
  simp only [short12,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact resolved_below (μ := 25473/100000) h.r81 below
  · exact resolved_below (μ := 25473/100000) h.r91 below
  · exact resolved_below (μ := 25473/100000) h.r95 below
  · exact resolved_seed seed h.r99
  · exact resolved_below (μ := 25473/100000) h.r100 below

theorem matched (h : Selected12)
    (sel : ∀ {z : Fin 12 → ℂ}, (p : Chart z) → List.ofFn p.c ∈ words 12 →
      Optimal z → List.ofFn p.c ∈ short12)
    {z : Fin 12 → ℂ} (hz : Optimal z) : Matches z (points root) :=
  matched_of_selection (by decide) sel h.resolved hz

end Selected12

end Erdos1045.Small
