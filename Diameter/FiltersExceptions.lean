module

public import Diameter.FiltersNarrow
public import Diameter.BoxSamplesHigh
public import Diameter.IntervalPotential

@[expose] public section

namespace Erdos1045.Filters

variable {m x : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {θ : Fin (2*m) → ℝ}
  {Y : ZMod (2*m) → ℂ}

omit [NeZero m] in
theorem extra_cases {a : Sample} (ha : a ∈ extra m) :
    (m = 17 ∧ a = ⟨992,4365269,1020232,false,2909153,2369640⟩) ∨
    (m = 20 ∧ a = ⟨4032,4406278,1029700,false,2486777,2411189⟩) := by
  unfold extra at ha
  split at ha
  · exact Or.inl ⟨rfl, List.mem_singleton.mp ha⟩
  · exact Or.inr ⟨rfl, List.mem_singleton.mp ha⟩
  · contradiction

theorem facts_of_moment (hl : 17 ≤ m) (hu : m ≤ 63)
    (h₄ : ∀ a ∈ extra m, a.x = x → a.Moment m) : Facts m x := by
  refine ⟨fun _ ha => Box.sample_pv_high hl hu ha, fun _ ha => Sample.td hl hu ha, ?_⟩
  intro a ha he
  refine ⟨?_, h₄ a ha he⟩
  rcases extra_cases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Sample.td17_992
  · exact Sample.td20_4032

theorem Ready.candidates (h : Ready (word m x) z θ Y) (hl : 17 ≤ m) (hu : m ≤ 63)
    (hx : x ∈ reps m) :
    x = (reps m).headD 0 ∨ (m = 17 ∧ x = 992) ∨ (m = 20 ∧ x = 4032) := by
  by_cases h' : (m = 17 ∧ x = 992) ∨ (m = 20 ∧ x = 4032)
  · exact .inr h'
  refine .inl (h.narrow hl hu (facts_of_moment hl hu ?_) hx)
  intro a ha he
  exfalso
  apply h'
  rcases extra_cases ha with ⟨h₁,rfl⟩ | ⟨h₂,rfl⟩
  · exact .inl ⟨h₁,he.symm⟩
  · exact .inr ⟨h₂,he.symm⟩

end Erdos1045.Filters
