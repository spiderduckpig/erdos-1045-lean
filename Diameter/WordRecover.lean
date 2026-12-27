module

public import Diameter.WordRephase
public import Diameter.TailRecover
public import Diameter.ConvexChart

/-!
# Uniqueness transfer from the free variables of the contact chart
-/

@[expose] public section

namespace Erdos1045.Word

open Tail EvenContact
open Secant (center)

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Translation of the free field leaves the radial solution unchanged. -/
theorem solve_translate {v w : ZMod n → ℂ} {c : ℂ} (hv : ∀ i, v i = w i + c)
    (s : Fin n → Bool) (θ : Fin n → ℝ) : solve s θ v = solve s θ w := by
  have hp : transverse v = transverse w := by
    funext i
    simp only [transverse, edgeReal, Spectral.chord, hv, add_sub_add_right_eq_sub]
  have he : rhs s θ v = rhs s θ w := by
    funext q i
    simp only [rhs, r, p, hp]
  rw [solve, solve, he]

variable {x y : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}
  {X Y v w : ZMod (2 * m) → ℂ}

theorem Gauge.eq_of_free (hx : Gauge x) (hy : Gauge y) (hc : Contacts s x)
    (hd : Contacts s y)
    (hsx : Split (rotated (matchDirection x) (grid (center x))) X v m)
    (hsy : Split (rotated (matchDirection y) (grid (center y))) Y w m)
    (htx : Data m (rephase (matchDirection x)) v)
    (hty : Data m (rephase (matchDirection y)) w)
    (hqx : ∀ i, |radial (rotated (matchDirection x) (grid (center x))) i| ≤ 1.8)
    (hqy : ∀ i, |radial (rotated (matchDirection y) (grid (center y))) i| ≤ 1.8)
    (ht : rephase (matchDirection x) = rephase (matchDirection y))
    (hv : ∃ c : ℂ, ∀ i, v i = w i + c) : x = y := by
  obtain ⟨c, hv⟩ := hv
  have hn : 3 ≤ 2 * m := (show 3 ≤ 128 by decide).trans htx.hn
  have hq : radial (rotated (matchDirection x) (grid (center x))) =
      radial (rotated (matchDirection y) (grid (center y))) := by
    rw [original_solve hc hsx htx hqx, original_solve hd hsy hty hqy,
      ht, solve_translate hv]
  refine hx.eq_of_rephase hy hc hd ht ⟨c + X 0 - Y 0, fun i => ?_⟩
  rw [hsx.restore rfl hn, hsy.restore rfl hn, hv, hq]
  abel

end Erdos1045.Word
