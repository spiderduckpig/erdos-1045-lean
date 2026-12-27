module

public import Diameter.MatrixSector
public import Diameter.MatrixGrid

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix

variable {ι : Type*} [Fintype ι] {m n : ℕ} [NeZero m]
  {z₀ z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ}
  {e : ι → Fin n × Fin n} {lam : ι → ℝ} {t : ℝ} {D : SectorData m}
  {U : Rows m (Coord n)} {p : Fin m → ℝ}

/-- A certified exclusion matrix is strictly negative even at zero displacement,
because the homogenizing coordinate equals one. -/
theorem exclusion_lt (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc : Secant.Contacts z e)
    (hs : 0 ≤ slack D U p (z - z₀)) (hg : penalty U (z - z₀) = 0)
    (hM : NegDef (exclusionMatrix z₀ L K e lam t D U p)) :
    Real.log (Δ z) < t := by
  have hq := hM (lift (z - z₀)) (lift_ne_zero _)
  rw [quad_exclusionMatrix, hg] at hq
  linarith only [Secant.polynomial_upper h₀ hz hb hc lam t, hs, hq]

/-- At a feasible stationary reference the same test forces equality of coordinates
for any competitor with at least as large a product. -/
theorem stationary_eq (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc₀ : Secant.Contacts z₀ e) (hc : Secant.Contacts z e)
    (hlin : Secant.linear z₀ (z - z₀) = Secant.contactLinear z₀ (z - z₀) e lam)
    (hs : 0 ≤ slack D U 0 (z - z₀)) (hg : penalty U (z - z₀) = 0)
    (hM : NegDef (stationaryMatrix z₀ L K e lam D U))
    (hge : Real.log (Δ z₀) ≤ Real.log (Δ z)) : z = z₀ := by
  by_contra hne
  have hq := hM (coords (z - z₀)) (coords_ne_zero (sub_ne_zero.mpr hne))
  rw [quad_stationaryMatrix, hg] at hq
  linarith only [Secant.homogeneous_upper h₀ hz hb hc₀ hc hlin, hs, hq, hge]

/-- Direct link from the finite integer bounds to exclusion, with the row order
of the numerical certificate. -/
theorem VerifiedGrid.exclude {C : ℕ → ℕ → ℤ} (h : VerifiedGrid (2*n+1) C)
    (hA : OnGrid (affineOrder n) C (exclusionMatrix z₀ L K e lam t D U p))
    (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc : Secant.Contacts z e)
    (hs : 0 ≤ slack D U p (z - z₀)) (hg : penalty U (z - z₀) = 0) :
    Real.log (Δ z) < t :=
  exclusion_lt h₀ hz hb hc hs hg (h.negative (symmetrize_symm _) hA)

/-- Direct link from the finite integer bounds to uniqueness at a stationary point. -/
theorem VerifiedGrid.unique {C : ℕ → ℕ → ℤ} (h : VerifiedGrid (2*n) C)
    (hA : OnGrid (order n) C (stationaryMatrix z₀ L K e lam D U))
    (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc₀ : Secant.Contacts z₀ e) (hc : Secant.Contacts z e)
    (hlin : Secant.linear z₀ (z - z₀) = Secant.contactLinear z₀ (z - z₀) e lam)
    (hs : 0 ≤ slack D U 0 (z - z₀)) (hg : penalty U (z - z₀) = 0)
    (hge : Real.log (Δ z₀) ≤ Real.log (Δ z)) : z = z₀ :=
  stationary_eq h₀ hz hb hc₀ hc hlin hs hg (h.negative (symmetrize_symm _) hA) hge

/-- The finite grid theorem is obtained by reducing a purely integer check. -/
theorem verifiedGrid_of_check {d k w : ℕ} {Z : ℕ → ℕ → ℤ} {rows : ℕ → ℕ}
    (h : check d k Z (fun i j => gridBox (grid w rows i j)) = true) :
    VerifiedGrid d (grid w rows) := by
  intro A hs hA
  exact negDef_of_grid hs hA h

end Erdos1045.SecantMatrix
