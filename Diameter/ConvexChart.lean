module

public import Diameter.ConvexChartPoints
public import Diameter.EvenContact

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Word (matchDirection)
open Secant (center)
open Tail (Split rotated grid radial rephase Half spin mean)

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {s : Fin (2*m) → Bool}
  {X v : ZMod (2*m) → ℂ}

theorem half_rephase (z : Fin (2*m) → ℂ) :
    Half (rephase (matchDirection z)) m := by
  rw [Tail.half_word_iff]
  intro i
  rw [rephase, rephase, Word.matchDirection_half]

/-- Rotation to the mean-zero gauge preserves the length of each selected crossing. -/
theorem original_seam (hc : Word.Contacts s z)
    (hs : Split (rotated (matchDirection z) (grid (center z))) X v m)
    (hn : 3 ≤ 2*m) (i : Fin (2*m)) :
    ‖seam s (rephase (matchDirection z)) v
      (radial (rotated (matchDirection z) (grid (center z)))) i‖ = 2 := by
  have hp (j : Fin (2*m)) :
      point (rephase (matchDirection z)) (rotated (matchDirection z) (grid (center z))) j =
      spin (mean (matchDirection z)) * z j := (hc.rephased_point j).symm
  rw [← crossing_norm s (half_rephase z) hs.period rfl (hs.transverse_eq rfl hn),
    hp, hp, ← mul_sub, norm_mul, Tail.norm_spin, one_mul, hc.crossing]

/-- The observed radial coordinate solves the contact equation in the new gauge. -/
theorem original_eq (hc : Word.Contacts s z)
    (hs : Split (rotated (matchDirection z) (grid (center z))) X v m)
    (hd : Data m (rephase (matchDirection z)) v)
    (hq : ∀ i, |radial (rotated (matchDirection z) (grid (center z))) i| ≤ 1.8) :
    radial (rotated (matchDirection z) (grid (center z))) =
      rhs s (rephase (matchDirection z)) v
        (radial (rotated (matchDirection z) (grid (center z)))) := by
  funext i
  exact fixed_of_seam hd.hn (hd.domain s hq i) (hq i)
    (original_seam hc hs (le_trans (by decide : 3 ≤ 128) hd.hn) i)

/-- The solution used in the chart is the radial coordinate of the original polygon. -/
theorem original_solve (hc : Word.Contacts s z)
    (hs : Split (rotated (matchDirection z) (grid (center z))) X v m)
    (hd : Data m (rephase (matchDirection z)) v)
    (hq : ∀ i, |radial (rotated (matchDirection z) (grid (center z))) i| ≤ 1.8) :
    radial (rotated (matchDirection z) (grid (center z))) =
      solve s (rephase (matchDirection z)) v :=
  hd.unique s hq (original_eq hc hs hd hq)

end Erdos1045.EvenContact

