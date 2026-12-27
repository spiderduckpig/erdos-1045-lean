module

public import Diameter.Defs
public import Diameter.FrozenWinning
public import Diameter.BoxFinalTest
public import Diameter.ConeMatchLarge

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (grid mean edgeReal Split rephase rotated)
open Erdos1045.Spectral (V)
open Word (matchDirection)
open Secant (center)

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}

/-- Selection of the balanced triple without any gauge condition. -/
theorem balanced_large (hn : 128 ≤ 2 * m) (ho : BoundaryOrder z) (hz : Optimal z)
    (hw : Word.Anti s) (hc : Word.Contacts s z) : Word.Balanced s := by
  obtain ⟨hg,ho',hd⟩ := Word.normalize_ccw (by omega) ho
  exact (winning hn ho' (hd.optimal hz) hg hw (hd.contacts hc)
    (Box.Green.sign_test_large (by omega))).1

/-- All diameter contacts of an ordered maximum, up to the choice of starting label. -/
theorem canonical_large (hn : 128 ≤ 2 * m) (ho : BoundaryOrder z) (hz : Optimal z) :
    ∃ t : Fin (2 * m), Word.Canonical (fun i => z (i + t)) := by
  obtain ⟨s, ⟨hw, hc⟩, _⟩ := Cone.contacts_large hn ho hz
  exact Word.canonicalize hz.1 hz.injective hc (balanced_large hn ho hz hw hc)

/-- The mean-zero chart neighborhood of each maximizing polygon. -/
theorem chart_large (hn : 128 ≤ 2 * m) (ho : BoundaryOrder z) (hz : Optimal z)
    (hg : Word.Gauge z) :
    let θ := matchDirection z
    let C := grid (center z)
    ∃ X v, Split (rotated θ C) X v m ∧ mean (rephase θ) = 0 ∧
      aS (rephase θ) < 8 / ((2 * m : ℕ) : ℝ) ∧
      √(V (edgeReal v)) < 5 / ((2 * m : ℕ) : ℝ) ∧ ∀ i, |Tail.radial (rotated θ C) i| ≤ 1.8 := by
  obtain ⟨s, ⟨hw, hc⟩, _⟩ := Cone.contacts_large hn ho hz
  obtain ⟨_, X, v, hs, hS, hW, hq, hθ⟩ := winning hn ho hz hg hw hc
    (Box.Green.sign_test_large (by omega))
  exact Tail.gauge rfl hn (matchDirection z) hs hθ hS hW hq

end Erdos1045.Frozen
