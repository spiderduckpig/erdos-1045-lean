module

public import Diameter.PerimeterSplit
public import Diameter.ConvexLift

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R : ℝ} {b l k : ℕ}

theorem exists_lift (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hk : 2 ≤ k) (hk' : k ≤ n / 2) : ∃ B, Lift z k B := by
  obtain ⟨B, h₁, h₂, h₃⟩ := ho.chord_lift hz hk hk'
  exact ⟨B, h₁, h₂, h₃⟩

/-- Linear estimate for any two positive chord offsets with a sum of at most half a turn. -/
theorem cone_split (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hb : 0 < b) (hl : 0 < l) (hk : b + l ≤ n / 2) {Mb Ml : ℝ}
    (hMb : Simple (angle n b) Mb) (hMl : Simple (angle n l) Ml) :
    sin (angle n (b + l)) * Y z R (b + l) ≤
      sin (angle n b) * (cos (angle n l) * Y z R b + Ml * V z R b) +
      sin (angle n l) * (cos (angle n b) * Y z R l + Mb * V z R l) := by
  obtain ⟨B, h⟩ := exists_lift ho hz (by omega) hk
  exact split_simple hz hR hb hl hk h hMb hMl

end Erdos1045.Perimeter
