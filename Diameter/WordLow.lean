module

public import Diameter.WordSecant
import Diameter.BuildAfterStationaryValue40

/-!
# The matched comparisons for orders twelve and fourteen

All words are covered by five and nine dihedral orbits respectively.
At order fourteen the first representative has a different starting
point from the canonical word used by the stationary comparison.
-/

@[expose] public section

namespace Erdos1045.Word

open Secant Filters

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def losses12 : List ℕ := [0, 2, 4, 10]
def losses14 : List ℕ := [0, 2, 4, 8, 10, 18, 20, 42]

theorem cover12 (x : ℕ) (hx : x < 2 ^ 6) :
    Covered 6 (firstCode 6 :: losses12) x :=
  cover_of_masks (by decide) (by decide +kernel) x hx

theorem cover14 (x : ℕ) (hx : x < 2 ^ 7) :
    Covered 7 (firstCode 7 :: losses14) x :=
  cover_of_masks (by decide) (by decide +kernel) x hx

theorem description12 {L K B U : PairArray (2 * 6)} {τ δ a₀ v : ℝ}
    {y : Stationary.State (2 * 6)} (hn : NoLong 6) (hr : Region 6 B U τ δ)
    (hw : Winner (canonical 6) y L K B U τ δ a₀ v)
    (he : ∀ r ∈ losses12, Loser (word 6 r) B U τ δ) :
    Description (m := 6) (Stationary.points y) := by
  apply description_secant (by decide : 3 ≤ 6) hn _ hr hw
  intro s z ho hz
  exact hz.balanced_of_tail (by decide) ho (rs := firstCode 6 :: losses12) rfl
    (fun x hx _ => cover12 x hx) (fun r h => (he r h).excluded hr)

theorem description14 {L K B U : PairArray (2 * 7)} {τ δ a₀ v : ℝ}
    {y : Stationary.State (2 * 7)} (hn : NoLong 7) (hr : Region 7 B U τ δ)
    (hw : Winner (canonical 7) y L K B U τ δ a₀ v)
    (he : ∀ r ∈ losses14, Loser (word 7 r) B U τ δ) :
    Description (m := 7) (Stationary.points y) := by
  apply description_secant (by decide : 3 ≤ 7) hn _ hr hw
  intro s z ho hz
  exact hz.balanced_of_tail (by decide) ho (rs := firstCode 7 :: losses14) rfl
    (fun x hx _ => cover14 x hx) (fun r h => (he r h).excluded hr)

end Erdos1045.Word
