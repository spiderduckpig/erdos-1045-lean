module

public import Diameter.SmallSelected
public import Diameter.StationarySine14

@[expose] public section

namespace Erdos1045.Small

open Sine Stationary Stationary.Order14

structure Selected14 : Prop where
  r227 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [2,2,2,2,2,2,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)
  r261 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,2,2,2,2,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)
  r294 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,1,1,2,2,2,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)
  r304 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,2,1,1,2,2,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)
  r310 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,1,1,2,2,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)
  r314 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,2,1,1,2,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)
  r319 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,2,1,1,1,1,2,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)
  r321 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,2,1,1,2,1,1,2] →
    Optimal z → ∀ i, i < 14 → p.t i = seed.t i
  r323 : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,1,1,1,1,1,1,2] →
    Function.Injective z → F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ)

namespace Selected14

theorem below {z : Fin 14 → ℂ} (hz : Optimal z) :
    ((23588/100000:ℚ):ℝ) < Real.log (Δ z / (14:ℝ)^14) := by
  apply lt_trans _ (log_lower_14 hz)
  norm_num

theorem resolved (h : Selected14) : ∀ c ∈ short14, Resolved (points root) c := by
  intro c hc
  simp only [short14,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact resolved_below (μ := 23588/100000) h.r227 below
  · exact resolved_below (μ := 23588/100000) h.r261 below
  · exact resolved_below (μ := 23588/100000) h.r294 below
  · exact resolved_below (μ := 23588/100000) h.r304 below
  · exact resolved_below (μ := 23588/100000) h.r310 below
  · exact resolved_below (μ := 23588/100000) h.r314 below
  · exact resolved_below (μ := 23588/100000) h.r319 below
  · exact resolved_seed seed h.r321
  · exact resolved_below (μ := 23588/100000) h.r323 below

theorem matched (h : Selected14)
    (sel : ∀ {z : Fin 14 → ℂ}, (p : Chart z) → List.ofFn p.c ∈ words 14 →
      Optimal z → List.ofFn p.c ∈ short14)
    {z : Fin 14 → ℂ} (hz : Optimal z) : Matches z (points root) :=
  matched_of_selection (by decide) sel h.resolved hz

end Selected14

end Erdos1045.Small
