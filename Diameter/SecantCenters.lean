module

public import Diameter.Defs
public import Diameter.SecantRows

/-!
# The forty individual certificates

Each field refers to a particular grid center. The finite dispatch proof
identifies these centers with the data in the stationary test. This lets
a direct calculation at one order be combined with an independent
calculation at another.
-/

@[expose] public section

namespace Erdos1045.Secant.Replay

open Stationary (Proposal Selected)

structure AtCenters
    (P : ∀ (m : ℕ) [NeZero m], Stationary.Grid.Input (2*m) → Prop) : Prop where
  ord48 : P 24 Stationary.Order48.center
  ord50 : P 25 Stationary.Order50.center
  ord52 : P 26 Stationary.Order52.center
  ord54 : P 27 Stationary.Order54.center
  ord56 : P 28 Stationary.Order56.center
  ord58 : P 29 Stationary.Order58.center
  ord60 : P 30 Stationary.Order60.center
  ord62 : P 31 Stationary.Order62.center
  ord64 : P 32 Stationary.Order64.center
  ord66 : P 33 Stationary.Order66.center
  ord68 : P 34 Stationary.Order68.center
  ord70 : P 35 Stationary.Order70.center
  ord72 : P 36 Stationary.Order72.center
  ord74 : P 37 Stationary.Order74.center
  ord76 : P 38 Stationary.Order76.center
  ord78 : P 39 Stationary.Order78.center
  ord80 : P 40 Stationary.Order80.center
  ord82 : P 41 Stationary.Order82.center
  ord84 : P 42 Stationary.Order84.center
  ord86 : P 43 Stationary.Order86.center
  ord88 : P 44 Stationary.Order88.center
  ord90 : P 45 Stationary.Order90.center
  ord92 : P 46 Stationary.Order92.center
  ord94 : P 47 Stationary.Order94.center
  ord96 : P 48 Stationary.Order96.center
  ord98 : P 49 Stationary.Order98.center
  ord100 : P 50 Stationary.Order100.center
  ord102 : P 51 Stationary.Order102.center
  ord104 : P 52 Stationary.Order104.center
  ord106 : P 53 Stationary.Order106.center
  ord108 : P 54 Stationary.Order108.center
  ord110 : P 55 Stationary.Order110.center
  ord112 : P 56 Stationary.Order112.center
  ord114 : P 57 Stationary.Order114.center
  ord116 : P 58 Stationary.Order116.center
  ord118 : P 59 Stationary.Order118.center
  ord120 : P 60 Stationary.Order120.center
  ord122 : P 61 Stationary.Order122.center
  ord124 : P 62 Stationary.Order124.center
  ord126 : P 63 Stationary.Order126.center

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atCenters_iff
    {P : ∀ (m : ℕ) [NeZero m], Stationary.Grid.Input (2*m) → Prop} :
    AtCenters P ↔ ∀ (m : ℕ) [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 63),
      P m (Proposal.choose m hl hu).center := by
  constructor
  · intro h m _ hl hu
    interval_cases m
    · exact h.ord48
    · exact h.ord50
    · exact h.ord52
    · exact h.ord54
    · exact h.ord56
    · exact h.ord58
    · exact h.ord60
    · exact h.ord62
    · exact h.ord64
    · exact h.ord66
    · exact h.ord68
    · exact h.ord70
    · exact h.ord72
    · exact h.ord74
    · exact h.ord76
    · exact h.ord78
    · exact h.ord80
    · exact h.ord82
    · exact h.ord84
    · exact h.ord86
    · exact h.ord88
    · exact h.ord90
    · exact h.ord92
    · exact h.ord94
    · exact h.ord96
    · exact h.ord98
    · exact h.ord100
    · exact h.ord102
    · exact h.ord104
    · exact h.ord106
    · exact h.ord108
    · exact h.ord110
    · exact h.ord112
    · exact h.ord114
    · exact h.ord116
    · exact h.ord118
    · exact h.ord120
    · exact h.ord122
    · exact h.ord124
    · exact h.ord126
  · intro h
    exact {
      ord48 := h 24 (by decide) (by decide)
      ord50 := h 25 (by decide) (by decide)
      ord52 := h 26 (by decide) (by decide)
      ord54 := h 27 (by decide) (by decide)
      ord56 := h 28 (by decide) (by decide)
      ord58 := h 29 (by decide) (by decide)
      ord60 := h 30 (by decide) (by decide)
      ord62 := h 31 (by decide) (by decide)
      ord64 := h 32 (by decide) (by decide)
      ord66 := h 33 (by decide) (by decide)
      ord68 := h 34 (by decide) (by decide)
      ord70 := h 35 (by decide) (by decide)
      ord72 := h 36 (by decide) (by decide)
      ord74 := h 37 (by decide) (by decide)
      ord76 := h 38 (by decide) (by decide)
      ord78 := h 39 (by decide) (by decide)
      ord80 := h 40 (by decide) (by decide)
      ord82 := h 41 (by decide) (by decide)
      ord84 := h 42 (by decide) (by decide)
      ord86 := h 43 (by decide) (by decide)
      ord88 := h 44 (by decide) (by decide)
      ord90 := h 45 (by decide) (by decide)
      ord92 := h 46 (by decide) (by decide)
      ord94 := h 47 (by decide) (by decide)
      ord96 := h 48 (by decide) (by decide)
      ord98 := h 49 (by decide) (by decide)
      ord100 := h 50 (by decide) (by decide)
      ord102 := h 51 (by decide) (by decide)
      ord104 := h 52 (by decide) (by decide)
      ord106 := h 53 (by decide) (by decide)
      ord108 := h 54 (by decide) (by decide)
      ord110 := h 55 (by decide) (by decide)
      ord112 := h 56 (by decide) (by decide)
      ord114 := h 57 (by decide) (by decide)
      ord116 := h 58 (by decide) (by decide)
      ord118 := h 59 (by decide) (by decide)
      ord120 := h 60 (by decide) (by decide)
      ord122 := h 61 (by decide) (by decide)
      ord124 := h 62 (by decide) (by decide)
      ord126 := h 63 (by decide) (by decide) }

/-- A direct existence proof can give this field as a selected
configuration together with its center equality. -/
def HasRoot (m : ℕ) [NeZero m] (Y : Stationary.Grid.Input (2*m)) : Prop :=
  ∃ r : Selected m, r.center = Y

abbrev RootRows := AtCenters HasRoot

def HasComparison (m : ℕ) [NeZero m] (Y : Stationary.Grid.Input (2*m)) : Prop :=
  Compares (m := m) Y

abbrev ComparisonRows := AtCenters HasComparison

theorem rootRows_iff : RootRows ↔ Roots := atCenters_iff (P := HasRoot)

theorem comparisonRows_iff : ComparisonRows ↔ Comparisons :=
  atCenters_iff (P := HasComparison)

theorem accepted_of_rows (hr : RootRows) (hc : ComparisonRows) : AllAccepted :=
  all_accepted_iff.mpr ⟨rootRows_iff.mp hr, comparisonRows_iff.mp hc⟩

end Erdos1045.Secant.Replay
