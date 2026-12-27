module

public import Diameter.SmallConclusion
public import Diameter.StationarySine8
import Diameter.BuildAfterSmallSymmetry10

@[expose] public section

noncomputable section

namespace Erdos1045.Small

open Sine Stationary Stationary.Order8

structure Catalog8 : Prop where
  r0 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,6] →
    Function.Injective z → F p.slotsFn < level 8 ((2235/10000:ℚ):ℝ)
  r1 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,5] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r2 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,3,4] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r3 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [2,2,4] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r5 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,4] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r4 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [2,3,3] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r6 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,2,3] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r7 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,1,3] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r8 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,2,2] →
    Optimal z → ∀ i, i < 8 → p.t i = seed.t i
  r9 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,1,2,2] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)
  r10 : ∀ {z : Fin 8 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,2] →
    Function.Injective z → F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ)

theorem below_eight {z : Fin 8 → ℂ} (hz : Optimal z) :
    ((22350/100000:ℚ):ℝ) < Real.log (Δ z / (8:ℝ)^8) := by
  apply lt_trans _ (log_lower_8 hz)
  norm_num

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem Catalog8.resolved (h : Catalog8) : ∀ c ∈ words 8, Resolved (points root) c := by
  intro c hc
  rw [words_8] at hc
  simp only [words8,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine resolved_below (μ := 2235/10000) h.r0 ?_
    intro z hz
    apply lt_trans _ (log_lower_8 hz)
    norm_num
  · exact resolved_below (μ := 22350/100000) h.r1 below_eight
  · exact resolved_below (μ := 22350/100000) h.r2 below_eight
  · exact resolved_below (μ := 22350/100000) h.r3 below_eight
  · exact resolved_below (μ := 22350/100000) h.r5 below_eight
  · exact resolved_below (μ := 22350/100000) h.r4 below_eight
  · exact resolved_below (μ := 22350/100000) h.r6 below_eight
  · exact resolved_below (μ := 22350/100000) h.r7 below_eight
  · exact resolved_seed seed h.r8
  · exact resolved_below (μ := 22350/100000) h.r9 below_eight
  · exact resolved_below (μ := 22350/100000) h.r10 below_eight

theorem Catalog8.matched (h : Catalog8) {z : Fin 8 → ℂ} (hz : Optimal z) :
    Matches z (points root) :=
  all_matched (by decide) h.resolved hz

theorem Catalog8.optimal (h : Catalog8) : Optimal (points root) :=
  optimal_of_matched canonical.1 h.matched

theorem Catalog8.value (h : Catalog8) : M 8 = Δ (points root) := h.optimal.2.symm

theorem Catalog8.bounds (h : Catalog8) :
    (target : ℝ) < Real.log (M 8 / (8:ℝ)^8) ∧
    Real.log (M 8 / (8:ℝ)^8) < (target : ℝ) + 1/10^20 := by
  rw [h.value]
  exact value_bounds

end Erdos1045.Small
