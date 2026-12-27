module

public import Diameter.Defs
public import Diameter.BoxSelection
import Diameter.BuildAfterEvenContact

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word Finset

/-- At a given threshold, either the runs already have admissible intermediate
indices, or two opposite signs in one short arc admit a profitable exchange. -/
def ArcTest (m : ℕ) [NeZero m] (L : ℝ) : Prop :=
  ∀ s : Fin (2 * m) → Bool, Anti s → loss s ≤ L → ArcConclusion s

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {L d : ℝ}

theorem ArcTest.weaken (h : ArcTest m L) (hd : d ≤ L) : ArcTest m d :=
  fun s hs hl => h s hs (hl.trans hd)

theorem ArcTest.nonneg (h : ArcTest m L) (hL : 0 ≤ L) (hk : FarBound m)
    (hs : Anti s) : 0 ≤ loss s :=
  loss_nonneg_of_arcs hk (fun x hx hl => h x hx (hl.le.trans hL)) hs

theorem ArcTest.box_best (h : ArcTest m L) (hL : 0 ≤ L) (hk : FarBound m)
    {f : Fin (2 * m) → ℝ} (hf : InBox (amplitude (2 * m)) f) :
    V f ≤ score (canonical m) :=
  V_box_upper (fun _ hs => score_le_of_loss (h.nonneg hL hk hs)) hf

theorem ArcTest.localTriple (h : ArcTest m 13) (hk : FarBound m) (hs : Anti s)
    (hl : loss s ≤ 13) : LocalTriple s := by
  rcases h s hs hl with h₀ | ⟨t, ht, hg⟩
  · exact h₀
  · have ht' := h.nonneg (by norm_num) hk (ht.anti hs)
    linarith [loss_trans s t]

theorem ArcTest.top_two (h : ArcTest m 13) (hk : FarBound m)
    (hp : price m (width m) ≤ 13) (hs : Anti s) :
    loss s ≤ 13 ↔ Balanced s ∨ Runner s := by
  constructor
  · intro hl
    exact (h.localTriple hk hs hl).top_two hk hl
  · rintro (hb | hr)
    · rw [loss_balanced hb]
      norm_num
    · rw [hr.gap]
      exact hp

theorem ArcTest.separation (h : ArcTest m 13) (hk : FarBound m)
    (hd : d ≤ 13) (hp : d < price m (width m)) (hs : Anti s)
    (hn : ¬ Balanced s) : d < loss s := by
  by_contra! hl
  exact hl.not_gt ((h.localTriple hk hs (hl.trans hd)).separation hk hd hp hn)

theorem ArcTest.best_iff (h : ArcTest m 13) (hk : FarBound m)
    (hp : 0 < price m (width m)) (hs : Anti s) :
    score s = score (canonical m) ↔ Balanced s := by
  refine ⟨fun he => ?_, score_of_balanced⟩
  by_contra hn
  have hh := h.separation hk (by norm_num) hp hs hn
  simp [loss, scaledGain, he] at hh

theorem ArcTest.second_iff (h : ArcTest m 13) (hk : FarBound m)
    (h₀ : 0 < price m (width m)) (h₁ : price m (width m) ≤ 13)
    (hs : Anti s) :
    loss s = price m (width m) ↔ Runner s := by
  refine ⟨fun he => ?_, Runner.gap⟩
  apply ((h.top_two hk h₁ hs).mp (he.trans_le h₁)).resolve_left
  intro hb
  exact h₀.ne (he.symm.trans (loss_balanced hb)).symm

theorem ArcTest.runner_upper (h : ArcTest m 13) (hk : FarBound m)
    (h₁ : price m (width m) ≤ 13) (hs : Anti s) (hn : ¬ Balanced s) :
    price m (width m) ≤ loss s := by
  by_cases hl : loss s ≤ 13
  · exact (((h.top_two hk h₁ hs).mp hl).resolve_left hn).gap.ge
  · exact h₁.trans (le_of_not_ge hl)

theorem ArcTest.variance13 (h : ArcTest m 13) (hk : FarBound m)
    (hs : Anti s) (hl : loss s ≤ 13) : HasVariance s (8 / 3) := by
  obtain ⟨r, u, v, h', hb⟩ := h.localTriple hk hs hl
  have he := h'.variance_le (h'.small_spread hk hb hl)
  norm_num at he
  exact he

theorem LocalTriple.variance27 (h : LocalTriple s) (hk : FarBound m)
    (hp : 12 < price m (width m)) (hl : loss s ≤ 27) : HasVariance s 6 := by
  obtain ⟨r, u, v, h', hb⟩ := h
  have he := h'.variance_le (h'.medium_spread hk hb hp hl)
  norm_num at he
  exact he

theorem balanced_variance (hs : Balanced s) : HasVariance s (2 / 3) := by
  obtain ⟨a, b, c, ⟨ha, hb, hc, ht, h₁, h₂, h₃, h₄, h₅, h₆⟩, hr⟩ := hs
  obtain ⟨u, h⟩ := sort_runs hr ha hb hc ht
  simpa using h.variance_le (k := 1) (by omega)

theorem ArcTest.variance27 (h : ArcTest m 27) (hk : FarBound m)
    (hp : 12 < price m (width m)) (hs : Anti s) (hl : loss s ≤ 27) :
    HasVariance s 6 ∨
    (∃ t, ShortMove s t ∧ HasVariance t 6) ∨
    (∃ t u, ShortMove s t ∧ ShortMove t u ∧ HasVariance u (2 / 3)) := by
  rcases h s hs hl with h₀ | ⟨t, ht, hg⟩
  · exact Or.inl (h₀.variance27 hk hp hl)
  have ht' := ht.anti hs
  have h₁ : loss t < 14 := by linarith [loss_trans s t]
  rcases h t ht' (by linarith) with h₂ | ⟨u, hu, hg'⟩
  · exact Or.inr (Or.inl ⟨t, ht, h₂.variance27 hk hp (by linarith)⟩)
  have h₃ : loss u < 1 := by linarith [loss_trans t u]
  have hb : Balanced u := by
    by_contra hn
    have h₄ := (h.weaken (show (13 : ℝ) ≤ 27 by norm_num)).separation hk
      (by norm_num) hp (hu.anti ht') hn
    linarith
  exact Or.inr (Or.inr ⟨t, u, ht, hu, balanced_variance hb⟩)

theorem ArcTest.tail_move (h : ArcTest m 135) (hk : FarBound m)
    (hs : Anti s) (hn : ¬ Balanced s) (hl : loss s ≤ 135) :
    ∃ t, Anti t ∧ (univ.filter fun i => s i ≠ t i).card ≤ 4 ∧
      6 ≤ ((2 * m : ℕ) : ℝ) ^ 2 * (score t - score s) :=
  (h s hs hl).tail_move hk hs hn

theorem filter_move (hk : FarBound m) (hn : ¬ Balanced s)
    (h : ArcConclusion s ∨ ∃ i, 0 < scaledGain s (switch s i)) :
    ∃ t, Move s t ∧ loss t < loss s := by
  rcases h with h | ⟨i, hi⟩
  · obtain ⟨t, ht, hg⟩ := h.improve hk hn
    exact ⟨t, ht, by linarith [loss_trans s t]⟩
  · exact ⟨_, Or.inl ⟨i, rfl⟩, by linarith [loss_trans s (switch s i)]⟩

end Erdos1045.Box
