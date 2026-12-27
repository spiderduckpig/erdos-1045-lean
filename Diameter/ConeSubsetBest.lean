module

public import Diameter.FiltersBoundary
public import Diameter.FiltersPrices
public import Diameter.FiltersSmall
public import Diameter.IntervalScoresSmall
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterStationaryGrid110MidPart01

/-! # Sign bounds at orders 20 through 32 -/

@[expose] public section

namespace Erdos1045.Cone

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def subsetCheck (m : ℕ) (p : List Price) : Bool :=
  let fs := fees m p
  let limit := cost fs (balancedCode m) + 1000*8 + m^2
  (smallReps m).all fun x => decide (limit < cost fs x) || orbitCheck m [balancedCode m] x

private theorem subset_best_of_check {m : ℕ} [NeZero m] {p : List Price}
    (hl : 8 ≤ m) (hu : m ≤ 16) (ha : Accurate m 1000 p) (hc : subsetCheck m p = true)
    (s : Fin (2*m) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical m) := by
  obtain ⟨x,hx,rfl⟩ := word_surjective hs
  by_contra! h
  have hneg : loss m x < 0 := by
    rw [loss]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)
  obtain ⟨r,hr,ho⟩ := cover_small hl hu x hx
  have ht := ho.invariant (by omega) hx (loss_invariant m)
  have hb : loss m r < ((8:ℕ):ℝ) := by rw [ht]; exact hneg.trans (by norm_num)
  have hf := cost_bound ha hb
  unfold subsetCheck at hc
  have hw := List.all_eq_true.mp hc r hr
  rw [Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · exact (not_lt.mpr hf) (of_decide_eq_true hw)
  obtain ⟨y,hy,g⟩ := orbitCheck_sound hw
  rw [List.mem_singleton] at hy
  subst y
  have he := (ho.trans g).invariant (by omega) hx (loss_invariant m)
  rw [loss, word_balancedCode, sub_self, mul_zero] at he
  exact hneg.ne he.symm

private def slicePrices10 : List Price := [
  ⟨false, 1525⟩, ⟨false, 6455⟩, ⟨false, 6209⟩, ⟨false, 3613⟩, ⟨false, 0⟩,
  ⟨true, 3613⟩, ⟨true, 6209⟩, ⟨true, 6455⟩, ⟨true, 1525⟩]

private theorem sliceAccurate10 : Accurate 10 1000 slicePrices10 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck10 (by decide +kernel)

private def slicePrices11 : List Price := [
  ⟨false, 526⟩, ⟨false, 6149⟩, ⟨false, 6656⟩, ⟨false, 4784⟩, ⟨false, 1719⟩,
  ⟨true, 1719⟩, ⟨true, 4784⟩, ⟨true, 6656⟩, ⟨true, 6149⟩, ⟨true, 526⟩]

private theorem sliceAccurate11 : Accurate 11 1000 slicePrices11 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck11 (by decide +kernel)

private def slicePrices12 : List Price := [
  ⟨true, 450⟩, ⟨false, 5749⟩, ⟨false, 6883⟩, ⟨false, 5640⟩, ⟨false, 3113⟩,
  ⟨false, 0⟩, ⟨true, 3113⟩, ⟨true, 5640⟩, ⟨true, 6883⟩, ⟨true, 5749⟩,
  ⟨false, 450⟩]

private theorem sliceAccurate12 : Accurate 12 1000 slicePrices12 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck12 (by decide +kernel)

private def slicePrices13 : List Price := [
  ⟨true, 1398⟩, ⟨false, 5286⟩, ⟨false, 6948⟩, ⟨false, 6248⟩, ⟨false, 4221⟩,
  ⟨false, 1483⟩, ⟨true, 1483⟩, ⟨true, 4221⟩, ⟨true, 6248⟩, ⟨true, 6948⟩,
  ⟨true, 5286⟩, ⟨false, 1398⟩]

private theorem sliceAccurate13 : Accurate 13 1000 slicePrices13 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck13 (by decide +kernel)

private def slicePrices14 : List Price := [
  ⟨true, 2315⟩, ⟨false, 4783⟩, ⟨false, 6894⟩, ⟨false, 6665⟩, ⟨false, 5090⟩,
  ⟨false, 2730⟩, ⟨false, 0⟩, ⟨true, 2730⟩, ⟨true, 5090⟩, ⟨true, 6665⟩,
  ⟨true, 6894⟩, ⟨true, 4783⟩, ⟨false, 2315⟩]

private theorem sliceAccurate14 : Accurate 14 1000 slicePrices14 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck14 (by decide +kernel)

private def slicePrices15 : List Price := [
  ⟨true, 3201⟩, ⟨false, 4255⟩, ⟨false, 6753⟩, ⟨false, 6932⟩, ⟨false, 5761⟩,
  ⟨false, 3762⟩, ⟨false, 1304⟩, ⟨true, 1304⟩, ⟨true, 3762⟩, ⟨true, 5761⟩,
  ⟨true, 6932⟩, ⟨true, 6753⟩, ⟨true, 4255⟩, ⟨false, 3201⟩]

private theorem sliceAccurate15 : Accurate 15 1000 slicePrices15 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck15 (by decide +kernel)

private def slicePrices16 : List Price := [
  ⟨true, 4057⟩, ⟨false, 3713⟩, ⟨false, 6547⟩, ⟨false, 7082⟩, ⟨false, 6271⟩,
  ⟨false, 4608⟩, ⟨false, 2428⟩, ⟨false, 0⟩, ⟨true, 2428⟩, ⟨true, 4608⟩,
  ⟨true, 6271⟩, ⟨true, 7082⟩, ⟨true, 6547⟩, ⟨true, 3713⟩, ⟨false, 4057⟩]

private theorem sliceAccurate16 : Accurate 16 1000 slicePrices16 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck16 (by decide +kernel)

theorem subset_best10 (s : Fin (2*10) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 10) :=
  subset_best_of_check (by decide) (by decide) sliceAccurate10 (by decide +kernel) s hs

theorem subset_best11 (s : Fin (2*11) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 11) :=
  subset_best_of_check (by decide) (by decide) sliceAccurate11 (by decide +kernel) s hs

theorem subset_best12 (s : Fin (2*12) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 12) :=
  subset_best_of_check (by decide) (by decide) sliceAccurate12 (by decide +kernel) s hs

theorem subset_best13 (s : Fin (2*13) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 13) :=
  subset_best_of_check (by decide) (by decide) sliceAccurate13 (by decide +kernel) s hs

theorem subset_best14 (s : Fin (2*14) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 14) :=
  subset_best_of_check (by decide) (by decide) sliceAccurate14 (by decide +kernel) s hs

theorem subset_best15 (s : Fin (2*15) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 15) :=
  subset_best_of_check (by decide) (by decide) sliceAccurate15 (by decide +kernel) s hs

theorem subset_best16 (s : Fin (2*16) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 16) :=
  subset_best_of_check (by decide) (by decide) sliceAccurate16 (by decide +kernel) s hs

theorem subset_best {m : ℕ} [NeZero m] (hl : 10 ≤ m) (hu : m ≤ 16)
    (s : Fin (2*m) → Bool) (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical m) := by
  interval_cases m
  · exact subset_best10 s hs
  · exact subset_best11 s hs
  · exact subset_best12 s hs
  · exact subset_best13 s hs
  · exact subset_best14 s hs
  · exact subset_best15 s hs
  · exact subset_best16 s hs

end Erdos1045.Cone
