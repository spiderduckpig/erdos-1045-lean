module

public import Diameter.Defs
public import Diameter.RegularFurtherGrid
public import Diameter.ConeFurther

/-!
# From the stationary comparison to the optimizer at orders 48 through 60

Localization bounds the intermediate chords. The spectral estimate then
selects the balanced orbit, on which the stationary comparison is sharp.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m]

theorem description_further {y : Stationary.State (2 * m)}
    {L K : Secant.PairArray (2 * m)} {a₀ v : ℝ}
    (hl : 24 ≤ m) (hu : m ≤ 30) (hw : GridWinner m y L K a₀ v) :
    Description (m := m) (Stationary.points y) := by
  have hl' : 8 ≤ m := by omega
  have hu' : m ≤ 63 := by omega
  obtain ⟨h, hr⟩ := local_further hl hu (fun _ => Cone.best_further hl hu)
  exact description_secant (by omega) (h.noLong hl' hu')
    (selects_further hl hu hr) hr hw

end Erdos1045.Word
