module

public import Diameter.FiltersExceptions
public import Diameter.IntervalFourth

@[expose] public section

namespace Erdos1045.Filters

variable {m x : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {θ : Fin (2*m) → ℝ}
  {Y : ZMod (2*m) → ℂ}

theorem exceptional_moment {a : Sample} (ha : a ∈ extra m) : a.Moment m := by
  rcases extra_cases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Sample.fourth17_992
  · exact Sample.fourth20_4032

/-- Every retained representative realizing an optimum has the balanced code. -/
theorem Ready.canonical (h : Ready (word m x) z θ Y) (hl : 17 ≤ m) (hu : m ≤ 63)
    (hx : x ∈ reps m) : x = (reps m).headD 0 :=
  h.narrow hl hu (facts_of_moment hl hu (fun _ ha _ => exceptional_moment ha)) hx

end Erdos1045.Filters
