module

public import Diameter.Defs
public import Diameter.IntervalPotentialSound

@[expose] public section

namespace Erdos1045.Filters.Potential

open Grid

/-- The finite calculation for a sample depends only on its integer data. -/
def check (m : ℕ) (a : Sample) := test m ⟨[], []⟩ a

def Ready (m : ℕ) : Prop :=
  ∃ t : Tables, valid m t ∧ tablesCheck (2*m) (rate m) t = true

theorem Ready.prove {m : ℕ} [NeZero m] {a : Sample}
    (hr : Ready m) (h : check m a = true) : a.TD m := by
  obtain ⟨t, hv, ht⟩ := hr
  exact sound hv ht h

theorem batch {m : ℕ} [NeZero m] {S : List Sample} {a : Sample}
    (hr : Ready m) (h : S.all (check m) = true) (ha : a ∈ S) : a.TD m :=
  hr.prove (List.all_eq_true.mp h a ha)

end Erdos1045.Filters.Potential
