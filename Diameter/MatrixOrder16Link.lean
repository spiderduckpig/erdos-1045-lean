module

public import Diameter.MatrixOrder16
public import Diameter.MatrixComparison
public import Diameter.FiltersSmall
import Diameter.BuildAfterWordCone

@[expose] public section

namespace Erdos1045.SecantMatrix.Order16

/-- The noncanonical representatives of the half-period words of length eight. -/
def losing : List ℕ := [12, 44, 20, 36, 42, 8, 18, 10, 4, 2, 0]

def centers : ℕ → ℕ → ℕ → ℤ
  | 12 => Order16Word12.centers
  | 44 => Order16Word44.centers
  | 20 => Order16Word20.centers
  | 36 => Order16Word36.centers
  | 42 => Order16Word42.centers
  | 8 => Order16Word8.centers
  | 18 => Order16Word18.centers
  | 10 => Order16Word10.centers
  | 4 => Order16Word4.centers
  | 2 => Order16Word2.centers
  | 0 => Order16Word0.centers
  | _ => 0

theorem verified {r : ℕ} (hr : r ∈ losing) : VerifiedGrid 33 (centers r) := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @Order16Word12.negative
  · exact @Order16Word44.negative
  · exact @Order16Word20.negative
  · exact @Order16Word36.negative
  · exact @Order16Word42.negative
  · exact @Order16Word8.negative
  · exact @Order16Word18.negative
  · exact @Order16Word10.negative
  · exact @Order16Word4.negative
  · exact @Order16Word2.negative
  · exact @Order16Word0.negative

theorem verifiedRoot : VerifiedGrid 32 Order16Root.centers := @Order16Root.negative

/-- Every half-word is carried to the balanced representative or to a word
for which the stored interval family has been certified. -/
theorem cover (x : ℕ) (hx : x < 2 ^ 8) :
    Filters.Orbit 8 x 24 ∨
      ∃ r ∈ losing, Filters.Orbit 8 x r ∧ VerifiedGrid 33 (centers r) := by
  obtain ⟨r, hr, horb⟩ := Filters.cover8 x hx
  change r ∈ 24 :: losing at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Or.inl horb
  · exact Or.inr ⟨r, hr, horb, verified hr⟩

variable {ι : Type*} [Fintype ι]
  {z₀ z : Fin 16 → ℂ} {L K : Fin 16 → Fin 16 → ℝ}
  {e : ι → Fin 16 × Fin 16} {lam : ι → ℝ} {t : ℝ} {D : SectorData 8}
  {U : Rows 8 (Coord 16)} {p : Fin 8 → ℝ}

theorem exclude {r : ℕ} (hr : r ∈ losing)
    (hA : OnGrid (affineOrder 16) (centers r) (exclusionMatrix z₀ L K e lam t D U p))
    (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc : Secant.Contacts z e)
    (hs : 0 ≤ slack D U p (z - z₀)) (hg : penalty U (z - z₀) = 0) :
    Real.log (Δ z) < t :=
  VerifiedGrid.exclude (n := 16) (verified hr) hA h₀ hz hb hc hs hg

theorem unique
    (hA : OnGrid (order 16) Order16Root.centers (stationaryMatrix z₀ L K e lam D U))
    (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc₀ : Secant.Contacts z₀ e) (hc : Secant.Contacts z e)
    (hlin : Secant.linear z₀ (z - z₀) = Secant.contactLinear z₀ (z - z₀) e lam)
    (hs : 0 ≤ slack D U 0 (z - z₀)) (hg : penalty U (z - z₀) = 0)
    (hge : Real.log (Δ z₀) ≤ Real.log (Δ z)) : z = z₀ :=
  VerifiedGrid.unique (n := 16) verifiedRoot hA h₀ hz hb hc₀ hc hlin hs hg hge

end Erdos1045.SecantMatrix.Order16
