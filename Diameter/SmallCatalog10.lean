module

public import Diameter.SmallConclusion
public import Diameter.StationarySine10
import Diameter.BuildAfterSmallSymmetry

@[expose] public section

noncomputable section

namespace Erdos1045.Small

open Sine Stationary Stationary.Order10

structure Catalog10 : Prop where
  r0 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,8] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r1 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,7] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r2 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,3,6] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r4 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [2,2,6] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r8 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,6] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r3 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,4,5] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r5 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [2,3,5] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r9 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,2,5] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r11 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,1,5] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r6 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [2,4,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r7 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [3,3,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r10 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,3,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r12 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,2,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r17 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,1,2,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r15 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,3,1,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r19 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,2,1,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r24 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,4] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r13 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,3,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r18 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,1,3,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r16 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,3,2,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r20 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,2,2,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r25 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,2,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r22 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,3,1,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r26 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,2,1,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r28 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,2,1,1,3] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r14 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,4,2] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r21 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,2,2,3,2] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r23 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [2,2,2,2,2] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r27 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,2,2,2] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r29 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,2,1,2,2] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r30 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,1,1,2,2] →
    Optimal z → ∀ i, i < 10 → p.t i = seed.t i
  r31 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,2,1,2,1,2] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)
  r32 : ∀ {z : Fin 10 → ℂ}, (p : Chart z) → List.ofFn p.c = [1,1,1,1,1,1,1,1,2] →
    Function.Injective z → F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ)

theorem below_ten {z : Fin 10 → ℂ} (hz : Optimal z) :
    ((22469/100000:ℚ):ℝ) < Real.log (Δ z / (10:ℝ)^10) := by
  apply lt_trans _ (log_lower_10 hz)
  norm_num

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem Catalog10.resolved (h : Catalog10) : ∀ c ∈ words 10, Resolved (points root) c := by
  intro c hc
  rw [words_10] at hc
  simp only [words10,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact resolved_below (μ := 22469/100000) h.r0 below_ten
  · exact resolved_below (μ := 22469/100000) h.r1 below_ten
  · exact resolved_below (μ := 22469/100000) h.r2 below_ten
  · exact resolved_below (μ := 22469/100000) h.r4 below_ten
  · exact resolved_below (μ := 22469/100000) h.r8 below_ten
  · exact resolved_below (μ := 22469/100000) h.r3 below_ten
  · exact resolved_below (μ := 22469/100000) h.r5 below_ten
  · exact resolved_below (μ := 22469/100000) h.r9 below_ten
  · exact resolved_below (μ := 22469/100000) h.r11 below_ten
  · exact resolved_below (μ := 22469/100000) h.r6 below_ten
  · exact resolved_below (μ := 22469/100000) h.r7 below_ten
  · exact resolved_below (μ := 22469/100000) h.r10 below_ten
  · exact resolved_below (μ := 22469/100000) h.r12 below_ten
  · exact resolved_below (μ := 22469/100000) h.r17 below_ten
  · exact resolved_below (μ := 22469/100000) h.r15 below_ten
  · exact resolved_below (μ := 22469/100000) h.r19 below_ten
  · exact resolved_below (μ := 22469/100000) h.r24 below_ten
  · exact resolved_below (μ := 22469/100000) h.r13 below_ten
  · exact resolved_below (μ := 22469/100000) h.r18 below_ten
  · exact resolved_below (μ := 22469/100000) h.r16 below_ten
  · exact resolved_below (μ := 22469/100000) h.r20 below_ten
  · exact resolved_below (μ := 22469/100000) h.r25 below_ten
  · exact resolved_below (μ := 22469/100000) h.r22 below_ten
  · exact resolved_below (μ := 22469/100000) h.r26 below_ten
  · exact resolved_below (μ := 22469/100000) h.r28 below_ten
  · exact resolved_below (μ := 22469/100000) h.r14 below_ten
  · exact resolved_below (μ := 22469/100000) h.r21 below_ten
  · exact resolved_below (μ := 22469/100000) h.r23 below_ten
  · exact resolved_below (μ := 22469/100000) h.r27 below_ten
  · exact resolved_below (μ := 22469/100000) h.r29 below_ten
  · exact resolved_seed seed h.r30
  · exact resolved_below (μ := 22469/100000) h.r31 below_ten
  · exact resolved_below (μ := 22469/100000) h.r32 below_ten

theorem Catalog10.matched (h : Catalog10) {z : Fin 10 → ℂ} (hz : Optimal z) :
    Matches z (points root) :=
  all_matched (by decide) h.resolved hz

theorem Catalog10.optimal (h : Catalog10) : Optimal (points root) :=
  optimal_of_matched canonical.1 h.matched

theorem Catalog10.value (h : Catalog10) : M 10 = Δ (points root) := h.optimal.2.symm

theorem Catalog10.bounds (h : Catalog10) :
    (target : ℝ) < Real.log (M 10 / (10:ℝ)^10) ∧
    Real.log (M 10 / (10:ℝ)^10) < (target : ℝ) + 1/10^20 := by
  rw [h.value]
  exact value_bounds

end Erdos1045.Small
