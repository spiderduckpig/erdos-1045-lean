module

public import Diameter.FiltersThreshold

@[expose] public section

namespace Erdos1045.Filters

open Box Word

/-- Every passing unbalanced word admits a strictly improving single flip.
The chosen slot and its antipode are switched together. -/
def SingleImproves (m : ℕ) [NeZero m] : Prop :=
  ∀ s : Fin (2*m) → Bool, Anti s →
    ((2*m : ℕ) : ℝ)^2 * (Box.score (Word.canonical m) - Box.score s) <
      (cutoff (2*m) : ℝ) →
    Balanced s ∨ ∃ i, Box.score s < Box.score (Box.switch s i)

theorem SingleImproves.improves {m : ℕ} [NeZero m] (h : SingleImproves m) :
    Improves m := by
  intro s hs hL
  rcases h s hs hL with hb | hf
  · exact .inl hb
  · exact .inr (.inl hf)

namespace Local

theorem unshift_balanced {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool}
    {t : Fin (2*m)} (hm : 3 ≤ m) (h : Balanced (fun i => s (i + t))) : Balanced s := by
  obtain ⟨u, hu⟩ := h.to_canonical
  refine (Balanced.iff_canonical hm).mpr ⟨u + t, fun i => ?_⟩
  rw [← add_assoc]
  exact hu i

theorem single_of_checks {m scale limit target : ℕ} [NeZero m] {p : List Price}
    {t : Grid.Tables} {tree : Tree} (hm : 9 ≤ m)
    (ht : Grid.tablesCheck (2*m) scale t = true) (ha : Accurate m scale p)
    (hl : cost (fees m p) (balancedCode m) + scale * cutoff (2*m) + m^2 ≤ limit)
    (hb : thresholdCheck m limit t p target = true)
    (hc : check m t p target tree 0 0 = true) : SingleImproves m := by
  intro s hs hL
  by_cases hf : NoFlip s
  · left
    obtain ⟨u, hu⟩ := orient s
    have hsu := hs.shift u
    obtain ⟨x, hx, he⟩ := word_surjective hsu
    have hL' : loss m x < (cutoff (2*m) : ℝ) := by
      rwa [loss, he, score_shift]
    have hf' : NoFlip (word m x) := he.symm ▸ hf.shift u
    have hstable := stable_of_noFlip ha hf'
    have ho : Oriented (word m x) := he.symm ▸ hu
    have hp := thresholdCheck_sound hm ht ha ((cost_bound ha hL').trans hl) ho hb
    have hbal := tree_sound (by omega) hx hc hstable hp
    rw [he] at hbal
    exact unshift_balanced (by omega) hbal
  · right
    unfold NoFlip at hf
    push Not at hf
    exact hf

end Local
end Erdos1045.Filters
