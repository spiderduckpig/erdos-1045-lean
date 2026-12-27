module

public import Diameter.WordVerified
public import Diameter.ConvexSmall

/-!
# Angle inputs to all stages of the finite induction
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

variable {n m : ℕ} [NeZero n] [NeZero m] {z : Fin n → ℂ}

theorem angles_of_optimal (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hz : Optimal z) (ho : BoundaryOrder z) (hg : Word.Gauge z) : Angles z := by
  intro j _ hs hd hv k hk hb i
  exact angle_of_small hl hu he ho hz.injective hz.1 hg hk hs hd hv hb i

theorem localizes_of_numeric (hl : 16 ≤ 2 * m) (hu : 2 * m ≤ 126)
    (hs : ∀ x : Fin (2 * m) → ℂ, Dual.Step m x)
    (hb : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ Box.score (Word.canonical m))
    (hg : GridChecks (2 * m)) (hr : Rectangles (2 * m))
    (hm : Matrices (2 * m)) (ht : Totals (2 * m) (Box.score (Word.canonical m))) :
    Word.Localizes m :=
  localizes_of_checks hl hu (fun _ => angles_of_optimal (even_two_mul m) hl hu) hs hb hg hr hm ht

end Erdos1045.Cone.Plain
