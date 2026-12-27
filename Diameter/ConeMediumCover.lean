module

public import Diameter.FiltersProofMedium
public import Diameter.FiltersDecisionA
public import Diameter.FiltersReverseA
public import Diameter.FiltersImprovement
public import Mathlib.Tactic.IntervalCases

/-!
# Retained sign words at orders 34 through 46

For half-lengths 17 through 20 the direct covers suffice. For 21 through 23
a local improvement gives a decreasing path to one of the stored words.
The cost comparison is applied only after this reduction.
-/

@[expose] public section

namespace Erdos1045.Cone

open Filters Filters.Local

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace Medium

def codes : ℕ → List ℕ
  | 17 => reps17
  | 18 => reps18
  | 19 => reps19
  | 20 => reps20
  | 21 => reps21
  | 22 => reps22
  | 23 => reps23
  | _ => []

private theorem one21 : SingleImproves 21 :=
  single_of_checks (by decide) gridCheck21 accurate21 limit21
    (by decide +kernel) treeCheck21

private theorem one22 : SingleImproves 22 :=
  single_of_checks (by decide) gridCheck22 accurate22 limit22
    (by decide +kernel) treeCheck22

private theorem one23 : SingleImproves 23 :=
  single_of_checks (by decide) gridCheck23 accurate23 limit23
    (by decide +kernel) treeCheck23

theorem retained {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 23)
    (x : ℕ) (hx : x < 2 ^ m) (hL : loss m x < (cutoff (2*m) : ℝ)) :
    Covered m (codes m) x := by
  interval_cases m
  · exact filtered17 x hx hL
  · exact filtered18 x hx hL
  · exact filtered19 x hx hL
  · exact filtered20 x hx hL
  · exact filtered21 one21.improves x hx hL
  · exact filtered22 one22.improves x hx hL
  · exact filtered23 one23.improves x hx hL

private def test (m : ℕ) (p : List Price) : Bool :=
  let fs := fees m p
  let limit := cost fs (balancedCode m) + 1000*8 + m^2
  (codes m).all fun x => decide (limit < cost fs x) || orbitCheck m [balancedCode m] x

private theorem test_sound {m : ℕ} [NeZero m] {p : List Price}
    (ha : Accurate m 1000 p) (ht : test m p = true) (x : ℕ)
    (hx : x ∈ codes m) (hh : loss m x < 0) : Orbit m x (balancedCode m) := by
  have hb : loss m x < ((8:ℕ):ℝ) := hh.trans (by norm_num)
  have hf := cost_bound ha hb
  unfold test at ht
  have hc := List.all_eq_true.mp ht x hx
  rw [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact False.elim ((not_lt.mpr hf) (of_decide_eq_true hc))
  obtain ⟨y,hy,ho⟩ := orbitCheck_sound hc
  rw [List.mem_singleton] at hy
  exact hy ▸ ho

private theorem nonpos {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 23) (x : ℕ)
    (hx : x ∈ codes m) (hh : loss m x < 0) : Orbit m x (balancedCode m) := by
  interval_cases m
  · exact test_sound accurate17 (by decide +kernel) x hx hh
  · exact test_sound accurate18 (by decide +kernel) x hx hh
  · exact test_sound accurate19 (by decide +kernel) x hx hh
  · exact test_sound accurate20 (by decide +kernel) x hx hh
  · exact test_sound accurate21 (by decide +kernel) x hx hh
  · exact test_sound accurate22 (by decide +kernel) x hx hh
  · exact test_sound accurate23 (by decide +kernel) x hx hh

end Medium

theorem best_medium {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 23)
    {s : Fin (2*m) → Bool} (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical m) := by
  obtain ⟨x,hx,rfl⟩ := word_surjective hs
  by_contra! h
  have hneg : loss m x < 0 := by
    rw [loss]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)
  obtain ⟨r,hr,ho⟩ := Medium.retained hl hu x hx (hneg.trans_le (by positivity))
  have ht := ho.invariant (by omega) hx (loss_invariant m)
  have hbal := Medium.nonpos hl hu r hr (ht.symm ▸ hneg)
  have he := (ho.trans hbal).invariant (by omega) hx (loss_invariant m)
  rw [loss, word_balancedCode, sub_self, mul_zero] at he
  exact hneg.ne he.symm

end Erdos1045.Cone
